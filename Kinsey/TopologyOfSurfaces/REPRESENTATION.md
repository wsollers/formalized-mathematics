# Representation

Declarations live in `Kinsey.TopologyOfSurfaces.ChapterNN` or
`Kinsey.TopologyOfSurfaces.Appendix`. A source ID and
its direct readable abbreviation denote the same declaration. Helpers, proofs
of intermediate facts and imported Mathlib files are not separate book items.

## Chapter 1

* The sandwich preview (`p012_l28`, printed 6, PDF 12, lines 28–31)
  is made precise by the ingredient identification and volume convention
  of Theorem 10.13 (printed 206, PDF 212). Each ingredient is the union
  of its pieces, not a list of separate bisection constraints. The same
  cut halves all three unions, with no connectedness or disjointness
  assumption. This is ordinary volume, not an arbitrary atomic measure.
* Indexed Euclidean point families use `Congruent` and `Similar`. Triangle
  area uses two lengths and the sine of the included angle. For whole sets
  the metric measures are Hausdorff measures (dimensions 1, 2, 3 include
  length, area, volume). The three-point curvature is unsigned Menger
  curvature, with the usual nonzero sides understood geometrically. No
  differentiability of arbitrary pictured shapes is assumed.
* `Equivalence` is used directly. `definition_1_2 X Y` means
  `Nonempty (X ≃ₜ Y)`; `definition_1_2_maps` unpacks both continuous maps.
  A family of spaces can be indexed by any type. A deformation of a compact
  figure in a Hausdorff ambient space is interpreted as a continuous family
  of embeddings, not an arbitrary homotopy. A genuine cut disconnecting a
  connected piece cannot be a continuous surjection.
* Planar models use `ℂ` or two real coordinates. Segments are nondegenerate,
  angular rays are graphs in bisector coordinates, arcs are injective interval
  traces and simple closed outlines are injective circle traces. This includes
  concave simple polygonal loops, not self-crossings. The convex-body argument
  also transports the filled regions. A slit has two separate banks, not just
  a deleted point. Radius and angle give interval factors for a cut annulus;
  the intact angular factor is `Circle`. The two-loop space uses the union
  of the two coordinate circles through `(1,1)`.
* A single handle and the remaining body are two cylinder charts meeting
  precisely on their end sections. `figure_1_2` compares their gluing with
  the two arcs of a circle times a section: take `Disc` for the solid or
  `Circle` for its skin. This is an intrinsic homeomorphism, not a claim
  about a particular motion in ambient space.
* The exercise uses ideal centerline strokes, not sets of filled pixels.
  `Drawing.Point` has a real line per open edge. Its two ends tend to their
  attached vertices; a loop contributes two incidences. Ordinary bends and
  subdivisions are suppressed. `BranchesAt` counts the arms of arbitrarily
  small punctured open neighborhoods. A connected arm of a smaller such
  neighborhood cannot meet two different arms of a larger one. This gives
  invariance under **arbitrary homeomorphisms**, not only graph isomorphisms.
  Counts at degrees 1, 3 and 4 distinguish the ten reduced graphs here;
  they are not proposed as complete invariants for general graphs.
* `Glyph.outline` records the tracing choices. In particular K has one
  four-way join; R has two distinct joins; Q crosses its loop; 1 has a foot;
  3 has a short middle branch; 4 closes and crosses; 8 has a common central
  vertex. A font with a smooth 3 instead gives an arc; a K with separate
  forks gives the H type. The exercise has no lettered subparts.
* `Globe` is the unit sphere in real three-space in coordinates `(z,t)`
  with squared radius `Complex.normSq z + t²`. The product topology suffices;
  the product sup norm is **not** its defining radius. A tangent field has
  zero Euclidean radial component. The sphere proof compares two explicit
  tangent frames by lifting a nonvanishing complex function through `exp`.
  At the equator their transition would give a continuous logarithm of the
  square map. The wind and temperature assertions apply to continuous spatial
  fields at each fixed time; no time regularity is needed.
* For the head example the disk-field formulation is the one indicated by
  the later application, printed pp. 202–203: either a zero occurs or both
  radial directions occur on the rim. In particular a field that never points
  inwards at the rim must vanish. This models directions, not physiology.
* `Encloses` concerns an embedded subset: its complement separates and has
  a component with compact closure. Both flags are classical indicators,
  not algorithms for arbitrary spaces. The cavity flag is invariant under
  homeomorphisms of ambient pairs, not asserted to be intrinsic to arbitrary
  abstract subspaces.

## Chapter 2

* `Point n` is `EuclideanSpace ℝ (Fin n)`. The plane is also modeled by `ℂ`
  with its Euclidean norm. Product coordinates `XY` and triples are used for
  topology and algebra; all round-disc tests there are sums of squares, not
  product-metric distances. The cylinder is the radius-one lateral surface
  with heights from −1 to 1. The two charts use chord length and height.
* Neighborhoods are open balls of positive radius. Set limit points include
  isolated members: `definition_2_2_3` is equivalent to closure membership,
  **not** punctured accumulation. A sequence limit point is a `MapClusterPt`
  at `atTop`, counting infinitely many indices, not distinct values. Source
  term 1 is index 0. The same shift puts the initial dyadic width at 2.
* For `B ⊆ A`, `traceSet A B` is the subset of the subtype `A` corresponding
  to `B`. Relative neighborhoods, closure and complements use this topology.
  General metric and topological statements specialize to the given Euclidean
  subspaces. Connectedness is `IsPreconnected`: there is no nonemptiness
  requirement in the division test. Compactness uses the metric equivalence
  between sequential compactness and `IsCompact`.
* Functions take an explicit codomain; `rangeFactorization` makes the actual
  range the target when required. Inverse images are not inverse maps. The
  cut keeps the crease on the left, while the fold uses the absolute first
  coordinate. The radial chart fixes the origin separately in the continuity
  argument. Only nonzero vectors have the stated unit normalization.
* Stereographic coordinates are in the orthogonal complement of the unit pole
  `v`. The point of tangency is `-v`: a chart coordinate `w` is the ambient
  point `w - v`. This gives equatorial radius 2. For Exercise 2.26(3), the
  projection formula and preservation of incidence work for arbitrary drawn
  arcs; for great-circle sides the projected regions and edges have explicit
  quadratic inequalities and equations.
* Fixed points and antipodal coincidence concern continuous maps only. The
  temperature application reuses the Chapter 1 circle argument. The two-sign
  contradictions exclude **surjections**, not constant maps to a two-point set.
* `CutLine = Circle × ℝ` gives a unit normal and signed offset. For a sweep
  distance `t` from the point `R • u`, the offset is `R - t`; reversing both
  entries interchanges the sides. `area` uses planar Lebesgue measure restricted
  to the region. For arbitrary bounded sets this measures outer area in each
  open half-plane; on measurable regions it is ordinary area. The line is
  null, so the two pieces add to the whole. No positive area, disjointness
  or connectedness is assumed. Arbitrarily choosing a bisector in each
  direction need not produce continuous or odd imbalance. Theorem 2.36
  instead projects the compact sets of bisectors with each weak sign onto
  the circle. Their overlap and monotonicity supply an interval on which
  the second imbalance crosses zero while the first stays zero.

## Chapter 3

* A specified family of basic neighborhoods is a `Set (Set X)`, not the
  entire neighborhood filter. `definition_3_3` is the two-axiom test before
  choosing a topology. `p043_l24` relates it to `IsTopologicalBasis` and
  `generateFrom`. Traces on a subset are inverse images along its subtype
  inclusion. Product rectangles have strict bounds; the literal inclusive
  bounds fail the Euclidean-open test.
* `Bool` names two labeled points; `false` and `true` represent 0 and 1 in
  the jump example. On three points an arrow from one vertex to another
  forces membership of the second in any open containing the first. Each
  diagram has a finite open-set list. Specialization recovers a diagram
  for every topology; distinct diagrams may describe the same topology.
  The T0 column asks whether the lists distinguish all pairs; each stronger
  condition here is equivalent to the list containing every subset.
* As in Chapter 2, connected means preconnected. Covers are indexed
  families and subcovers select indices. Sequence clusters count indices,
  not distinct values. The counterexample to the converse of compactness
  uses countable subsets of the reals with downward-closed opens. The
  square-sum model restricts `ℓ²` to finite support, with coordinate 1
  at index 0. The noncompact bounded set consists of the unit vectors,
  not their ambient space. Likewise, cofinite naturals are numbered from 0.
* `T3Space` and `T4Space` include the closed-point requirement. For the
  nonnormal product, `lowerPlane` is the product of two lower-limit lines,
  not the usual topology on pairs. Compact products use finite rectangular
  covers of slices and then a finite selection of the resulting tubes.
* `definition_3_33` gives the target of a surjection the coinduced topology.
  A `Setoid` models gluing; `Quotient` carries its identification topology.
  Each concrete model proves its exact fiber relation and a homeomorphism.
  The twisted seam pairs left height `y` with right height `1-y` in both
  directions. Its model rotates a segment through half a turn while its
  base traverses a circle. The disc collapse uses Chapter 1's `Globe`.
* `p060_l07` describes **open** class neighborhoods as unions of basic
  sets upstairs. The four `exercise_3_34` criteria describe membership
  in the full neighborhood filter: every representative has a relative
  ball in the pullback. Closedness of the compact model maps justifies the
  converse. Cylinder charts use Euclidean discs in an infinite strip;
  seam patches meet both sides and are clipped at the horizontal edges.

## Chapter 4

* An indexed cell records its intrinsic open core and **all** proper faces.
  The closed cell is the closure of that core. Its attaching frontier,
  closure minus core, is partitioned by the face cores. This expresses
  the recursive requirement with a finite transitive face set. It does not
  require an embedded closed ball or a face of every lower dimension.
  Disjointness compares different cells; `p063_l10` explains why. The
  literal exact-dimensional layers are distinct from cumulative skeletons.
  The segment supplies a concrete counterexample to face closure of the
  former. The two structures in 4.1 use supports and free box coordinates.
* Directed edge parameters increase with the arrows. Matched parameters
  and specified vertices generate an equivalence on the disjoint pieces.
  Concrete quotient models check the fibers, including their endpoints.
  A cut retains both banks. In 4.2 reversal pairs strip `i` with `n−1−i`
  (from zero); a fixed strip has the original twisted seam. The models
  describe intrinsic types, not knotting or linking of material strips.
* `figure_4_1_simplex` (p. 56, PDF 62) covers what Figure 4.1 draws, and the
  tetrahedron. The list in Definition 4.1 also allows other polygons and solid
  polyhedra. They fit the general `CellCondition`, but the theorem does not
  treat them.
* `figure_4_4` (p. 57, PDF 63) fixes coordinates for the drawings. The globe
  does not say which regions are filled, so the theorem covers three readings:
  the curves alone, the sphere with its axes, and the solid ball. In
  `figure_4_5` (pp. 57–58, PDF 63–64) the tetrahedron is arbitrary and the cube
  is fixed.
* `p068_l12` (p. 62, PDF 68:12–13) speaks of planar diagrams and complexes for
  "any surface". A planar diagram gives directions for building a complex
  (p. 61, PDF 67), and Definition 4.2 (p. 57, PDF 63) makes a complex a finite
  set of cells. So the sentence concerns compact surfaces; a noncompact space
  has no diagram (`p068_l12_noncompact`). Infinite complexes first appear on
  p. 78 (PDF 84), as a separate example. Nothing else is assumed except that
  the surface is not empty. For a space with boundary, `p068_l12_diagrams`
  starts from one diagram with at least two sides to each polygon and gives all
  larger numbers of polygons. Diagrams count as different when they have
  different numbers of polygons.
* `figure_4_10` and `figure_4_11` (pp. 60–61, PDF 66:13–67:13) build the
  complex from finitely many convex polygons and loose segments in the plane.
  Any sides may be glued, and any corners besides. Glued sides have equal
  lengths, because the page asks for half-discs and sectors with "matching
  radii". This limits only the drawing: a cell carries just the topology of a
  ball (p. 59, PDF 65), and by `unit_shapes` polygons with any numbers of sides,
  three or more, can be drawn with all sides of length one. The half-discs and sectors are
  given as plane sets, and the theorems say exactly which of their points are
  glued.
* `Surface X` is precisely Hausdorff separation and local open two-ball
  charts. It includes no compactness, connectedness, countability, choice
  of triangulation or classification. `LocalManifoldWithBoundary k X` is
  the separate chart test in dimension `k+1`; Definition 4.6 does not
  explicitly repeat separation. `BoundaryPoint` centers a half-ball
  chart at the marked point of its flat face. Exposed sides in a particular
  presentation are distinguished from this intrinsic test.
  In Figure 4.20 (pp. 66–67, PDF 72:5–73:2) `FreeSides` identifies the
  two tests for the cylinder and the band. Restrict the horizontal wrap
  to a small disc in the strip; at an endpoint of the interval this
  cuts out a half-disc. Restrict once more to a sheet of Example 7.18
  to descend the centered chart to the band.
* The sphere models are the Euclidean unit sphere for stereographic
  charts and Chapter 1's `Globe` for quotients and excisions. The torus
  is the circle product. For 4.4, compactness and the existence of
  nowhere-zero complex fields without continuous square roots distinguish
  the four choices. Independence asks that the product also lack a root.
  Nonorientability here is the book's embedded-band test. The projective
  disc identifies antipodes only on its rim. A `Patch` is an embedded
  closed disc with open core. Connected sums remove only the cores and
  use the supplied circle homeomorphism; independence of choices is not
  assumed. The two capping arguments use the actual remaining hemisphere.
  `exercise_4_7_surface` and `exercise_4_7_arbitrary` (p. 72, PDF 78) allow
  every pair of patches and every matching of the rims, and do not assume
  that the surfaces are compact or connected. `exercise_4_18_surface` (p. 86,
  PDF 92) takes two disjoint patches of one surface, which may lie in
  different components. `exercise_4_18_type` answers which surface it is. In
  one component the torus and the Klein bottle both occur; the exercise does
  not fix the matching of the rims, so neither is the single answer.
* `exercise_4_15` (p. 86, PDF 92:3–5) takes `m` and `n` positive, as sums of
  tori and projective planes. Both spaces are surfaces, hence have no boundary.
  Each pair of rims has its own matching, and the answer does not depend on it.
* Figure 4.18 turns the squared transverse coordinate of `Oval` by a
  half-turn. In the resulting open disc the two signs of the imaginary
  coordinate select opposite banks of the zipper; the diameter has both
  representatives. This chart covers the paired rim, not its two fixed
  endpoints. For Figure 4.19, wrapping the two signed coordinates of a
  small round disc gives the torus chart. Translating back by a corner
  clips it to the corresponding quarter-disc, including the two axes.
* `globeCoordinates` identifies `(z,t)` with `(Re z, Im z, t)` on the
  Euclidean sphere. For `p073_l16` (p. 67, PDF 73:15–18) and `p077_l04`
  (p. 71, PDF 77:4–8) we use the later double covers instead of drawing
  half-discs at seams. Exercise 7.8 restricts a sheet chart to a disc.
  The reflected square identification and the antipodal disc projection
  ensure these are charts on the stated quotients.
* A `Triangulation` covers the whole space by standard closed triangles;
  thus no isolated lower-dimensional pieces occur in this locally
  two-dimensional model. Vertex names are distinct within a face, the
  triples are unique and equality of zero-extended barycentric weights
  identifies precisely the common subfaces. The topology is final for
  the charts. Definition 4.9 uses finite families; the generalization
  on PDF 83 allows infinite families. Theorem 4.12 works for each such
  realization. Its universal version explicitly requires a triangulation
  to exist, so that the backward direction is not vacuous.
* `RingDrawing A S r` states what Figure 4.44 (p. 78) shows for a region
  `A`: a triangulation whose corners are where the circles of radius `r n`
  meet the axes, with eight triangles between circles `n` and `n+1` for each
  `n` in `S`, and with each circle made of triangle sides. Sides between two
  circles are not claimed to be straight. The open disc needs circles for all
  integers (Errata Kinsey-057); the disc with its rim needs only `n ≥ 0`.
* `MeshSpace` realizes a finite face list as nonnegative vertex weights
  of sum one supported on a single listed face. The charts extend weights
  by zero. Their images are compact, so the subspace topology is final.
  In Exercise 4.13, subtracting a common minimum recovers the weights
  from a direction before normalization. The bipyramid uses the positive
  and negative parts of the vertical coordinate for its two poles. The
  two tetrahedra occupy disjoint blocks of four labels; their realizations
  form a topological sum, not a wedge.
* For Exercises 4.10 and 4.13(3), each of the six labels stands for
  two opposite vectors. Twenty signed supporting planes give ten pairs
  of triangles. The difference of adjacent plane functionals reads off
  a positive multiple of the coefficient opposite their common edge.
  Maximizing the plane functional therefore gives a nonnegative expansion
  of every direction. Equality in the supporting inequality identifies
  the shared subface. Folding opposite directions uses the same antipodal
  fibers as the disc model, not a classification by Euler number.
* Closed incidence checks two sheets at every used edge and one finite
  cyclic fan at every used vertex. Boundary incidence allows exposed
  ends but forbids interior edges between rim vertices. Neither test
  assumes global connectedness. In finite lists the first vertex, first
  triangle and first corner have index zero. Barycentric subdivision uses
  incidence flags with separate occurrences, even for loop edges.
  `Bary.Realized K` is the space of such a pattern: one triangle for each
  face, glued along equally named sides and corners. `p081_l17` triangulates
  this space, which is what p. 75 calls a complex with triangular faces.
  Edges and vertices on no face are not part of it, as Definition 4.9 also
  uses triangles only.
  A finite edge-growth list stores the last triangle first and permits
  a free seed. The connected plane rules out the unqualified finite test.
* p. 74 says that each face of a 2-complex is a polygon. `figure_4_35` takes
  this as the setting: its complexes are the spaces `Pasted W`. Definition 4.1
  by itself gives no polygonal attaching map, so the record `p158_l02`, for
  arbitrary two-complexes, stays open.
* In `p093_l17` a star of two triangles that share one edge passes the closed
  chain test of Definition 4.16 although its vertex is on the boundary. After
  subdivision it is an open chain of four. Both forms satisfy condition (2).
* Exercise 4.19 asks about a triangulable surface. `exercise_4_19` takes a
  triangulation in the sense of Definition 4.16. Its boundary is the set of
  points with a half-disc chart at the edge (`BoundaryPoint`), not the
  unmatched edges, so the statement does not depend on the triangulation.
* `figure_4_60` (pp. 87–88, PDF 93–94) says that one obtains "something like
  Figure 4.60" for each piece of boundary. `RimRing` states it: triangles laid
  side by side in the ring `1 ≤ ‖z‖ ≤ 2`, with a map to the surface that is
  one-to-one on each triangle and on the inner circle. The ring holds every
  triangle that touches the piece, each once. Outer corners and sides may be
  repeated in the plane and identified in the surface. Definition 4.16 also
  allows a component that is one triangle, or a disc whose triangles all meet
  at one inner vertex. There the triangles fill the disc and leave no outer
  circle. The theorem gives the ring in every other case. We do not count them
  as an error, because the drawing is still a plane diagram of the part around
  the boundary.
* `figure_4_61` (p. 88, PDF 94:6–14) starts from a triangulation that meets
  Definition 4.16, as the proof on that page does. The first polygon comes from
  the closed surface with its boundary circles capped, not from gluing the
  rings of `figure_4_60`.
* Polygon words record direction relative to traversal. Corner classes
  are generated by matched endpoints. For Figure 4.55, `cornerPairs`
  matches starts to starts for twists and starts to ends for opposing
  sides, including the wrap at the last corner. Only the chosen label
  needs an explicit two-occurrence hypothesis in the cut argument.
  `IteratedSum` instead records
  actual quotient homeomorphisms, and `Perforated` uses finitely many
  disjoint closed patches in a standard closed model. The classification
  goals retain the Chapter 3 convention `PreconnectedSpace`. Literally,
  the empty space meets the closed hypotheses, and if one uses only
  Definition 4.6, a torus with a doubled point meets the local boundary
  hypotheses. Neither obstruction proves or refutes classification for
  nonempty Hausdorff surfaces. Those intended results remain open.
* `Pasted W` is the quotient of one closed disc for each word in the
  list `W`, with equal letters glued along their arrows. `Same W V` says
  that the two pasted spaces are homeomorphic. Cutting, regluing, folding
  and relabelling are proved as homeomorphisms of these spaces, so a
  reduction of a word never rests on a picture or an Euler number.
* `SumOf X Y S` says that `S` is homeomorphic to a connected sum of `X`
  and `Y` for some pair of patches and some circle homeomorphism between
  the rims. Statements such as Lemma 4.15 therefore produce one space that
  is a sum in both ways. They do not say that the sum is independent of
  the patches or of the rim map, which Kinsey leaves to the reader's trust.
* A finite triangle list becomes a list of three-letter words. For the
  lists of Exercises 4.13(5) and 4.16 and the ten triangles on p. 80 a
  written sequence of moves reduces this to a standard word. Lean checks
  every move by evaluation. The general development (`develop_mesh`) and
  the normal form of a paired word (`word_types`) do not use such lists.
* `triangulated_standard` is Theorem 4.14 for a nonempty connected
  Hausdorff space with a finite closed triangulation.
  `theorem_4_14_corrected` is the theorem for all nonempty compact connected
  surfaces, with no triangulation given.
* `p083_l04` (p. 77, PDF 83:4–5) has a compact surface as its only
  hypothesis; a surface is Hausdorff and has no boundary. The triangulation
  is finite, and is empty for the empty surface. The surface need not be
  connected. The proof covers it by discs, moves their rims by
  Theorem 10.16 until they cross finitely often, and cuts along them.
* `exercise_4_11` (p. 78, PDF 84) takes two surfaces with triangulations in the
  sense of `p083_l09`, which may be infinite, because the same page
  triangulates a noncompact surface. They need not be connected. The discs
  and the gluing are arbitrary and need not fit the triangulations.
  `exercise_4_11_compact` adds that the sum of two compact surfaces has a
  finite triangulation.
* `coordinate T x v` is the barycentric coordinate of `x` at the vertex `v`,
  zero off its triangle. The open star of a side is where both end
  coordinates are positive, and the open star of a vertex is where its own
  coordinate is. Figures 4.40 and 4.42 describe exactly these sets.
* `Holed X Y k` says that `X` is `Y` with the interiors of `k` disjoint closed
  discs removed. The answers to Exercise 4.21 have this form for a named `Y`.
  Lists 1, 2 and 4 as printed fail the chord condition of Definition 4.16
  (list 3 meets it). The book allows this: p. 87 subdivides a complex where
  needed before applying the definition (Kinsey-055). The proofs work on the
  printed lists without that condition. They read off the boundary circuits
  (`Circuits`), which Lean checks by evaluation, and cap each with a cone.
  The records are proved in Chapter 5 because naming the capped list uses its
  Euler number and directions. Exercise 5.14 states these counts as well.

## Chapter 5

* `theorem_5_14_corrected` (p. 107, PDF 113:2–5) takes orientability from
  Definition 4.7: no subspace is a Möbius band. The characteristic of a
  surface is that of any finite complex of dimension two that fills it. The
  surfaces are compact and connected without boundary, as printed, and
  nonempty. In `theorem_5_14_counterexample` the empty surface is given the
  complex without cells, whose characteristic is zero.
* `exercise_5_11_1` (p. 107, PDF 113:19) is about "any surfaces". Connected
  sums are defined for surfaces (Definition 4.8, p. 69), and p. 66 (PDF 72) says
  that spaces with boundary points are "not quite surfaces", so boundary is not
  considered. Connectedness is not assumed. Compactness is, because the
  characteristic is that of a complex (Definition 5.9, p. 97, PDF 103), which is a
  finite set of points, segments and polygons (Definitions 4.1 and 4.2, pp. 56–57,
  PDF 62–63), and so fills only compact spaces. `CellComplex` is looser: it also
  admits an open cell without faces, such as a whole plane. The three complexes
  are unrelated to each other.
* `p113_l14` (p. 107, PDF 113:6–16) reads "a twisted pair" as two equal
  letters with the same direction in a polygon whose sides are paired. The
  polygon need not be reduced first.
* `theorem_4_17_corrected` and `theorem_5_17_corrected` (pp. 87 and 108, PDF 93
  and 114) use Definition 4.6, so the boundary may be empty. Both pages assume
  a compact connected surface. Hausdorff is the standing assumption of p. 65.
  The removed discs are the interiors of separate closed discs. Theorem 5.17
  counts boundary circles by any parametrization of the boundary; `rims_exist`
  proves that one exists for every compact surface. Orientability and the
  characteristic are as in `theorem_5_14_corrected`.
* `exercise_5_17` (p. 109, PDF 115:12–13) is stated as an equivalence for every
  compact connected surface, so it also shows that the four surfaces have
  characteristic zero. Definition 3.14 admits the empty surface, which is listed
  separately. A complex for it has no cells; the complex of a nonempty surface
  has dimension two.
* `p114_l08_topology` (p. 108, PDF 114:8–12) takes any surface with finitely
  many boundary circles and any parametrization of them, as Definition 5.16
  does. Its second part assumes a complex of dimension two that fills the
  surface. The old cells keep their faces; each new disc has as faces the
  cells lying on its circle. `p114_l08_any` adds that for a compact connected
  surface the count is the same for every complex on either space.
* `HasDiagram X a` says that `X` is the closed surface of the polygon `a` with
  `a.holes` disjoint discs opened, and that the boundary of `X` consists of
  that many circles. `p110_l26_refinement` (p. 104) assumes of each complex
  what the page assumes: finitely many triangular cells, glued in any pattern,
  and a space that is a connected surface with or without boundary
  (Definition 4.6). Connectedness is the hypothesis of Theorems 4.14 and 4.17,
  which the page cites. No condition on the edges or stars is assumed.
* `p176_l15` (p. 170) starts from a list of polygons pasted along sides. The
  page also mentions vertices. In a connected surface two polygons cannot
  meet at a vertex alone, so gluing the sides gives all identifications.
* At `p097_l16` (printed p. 91, PDF 97:16–18) the author points ahead
  to Chapter 6. Compare two finite lists of chain groups at a common top
  degree. Isomorphisms in each degree preserve the ranks in Theorem 6.24.
  The two square identifications in Figure 6.1 have the same cell counts
  but distinct second groups by `p142_l15`. This is a comparison of the
  information in the invariants, not a proof of subdivision invariance.
* Graphs use Chapter 1's `Drawing` topology, with a nonempty vertex set,
  parallel edges, loops and the one-point tree allowed. `Links` names the
  two ends of each edge separately. `Reach` uses all edge-constant
  predicates and is compared with the equivalence closure of edge steps.
  An edge lies on a cycle if its ends remain connected without it. The
  independent cycle count is the number of edges outside a spanning tree.
  `SimpleGraph` is used for complete graphs and adjacency without multiplicity,
  not for the Euler count of a general drawing.
* Twice the graph Euler characteristic is twice the vertex count minus
  the total valence.
  Interior points have valence two, so inserting marks on either side of a
  homeomorphism contributes zero to this sum. This need not identify two
  marked graphs as isomorphic. A tree catalogue entry gives the parent of
  each successive vertex starting with vertex 1, with root 0.
  Exercise 5.2 (p. 92, PDF 98:9–13) asks for the drawings. Preserve
  vertex and edge incidence but not numbering or arrow direction.
  Starting with one vertex, extend across a cut until no vertex is
  missing. Theorem 5.5 then leaves no extra edge. For each of the 142
  possible extensions a finite certificate gives maps from a next-row
  drawing. Summing squared two-step walk counts gives the number of
  four-step walks by their midpoint. This separates these rows, not
  arbitrary trees. The unmarked-space reading is a separate claim.
* For the common subdivision (pp. 95–96, PDF 101:28–102:4), translate
  the real coordinate of a stroke so the mark is at zero. The two
  open halves use the charts $-\exp(-t)$ and $\exp(t)$. Tails at the
  new vertex together recover exactly a neighborhood of zero. Insert
  the remaining marks in the resulting drawing. Each open stroke stays
  inside one old stroke by connectedness, for both presentations.
* `CellEuler` sums signed cell contributions on an actual finite Chapter 4
  complex. `euler` and `Census` instead operate on vertex, edge and face
  counts, in that order. `Peels` and `Move` describe permitted changes in
  these counts. A proof about such changes does not supply the geometric
  moves. Square diagrams use equivalence classes of paired sides and paired
  endpoints. `Shell` retains face incidences and two-regular boundary and
  link data for counting, not spatial embeddings.
  In `Pyramid.shell`, a rim edge belongs to the base and one triangular
  wall, a spoke to the two consecutive walls. The apex link and base
  have the rim's cardinality; all other links and faces are triangles.
  In `ProjectiveShell.shell` the edges are exactly the two-element
  subsets of the listed triangles. The same corner sets define both
  the regular shell and its realization in `MeshSpace`. Transporting
  the tetrahedral charts would give four projective triangles, so the
  nonsphericity proof needs no classification of surfaces.
* In Theorem 5.12 a polyhedron is a list of polygons pasted along sides in
  pairs (`RegularPile`), as in the proof on p. 102: a pile of polygons whose
  unglued corners are collected into vertices. Every face has `n` sides, and
  `m` counts the corners pasted together at a vertex; for faces that meet a
  vertex once this is the number of faces there. Faces may also meet
  themselves or each other repeatedly, so the theorem is not limited to
  polyhedra with flat faces in space. The hypotheses `3 ≤ n` and `3 ≤ m` are
  the book's ("of course", p. 102, with the reason asked for in Exercise 5.6).
  "The only" is read as equality of the cell structures up to homeomorphism;
  side lengths and angles are not considered, since the book asks only for
  topological equivalence. In Figure 5.23 the solids are lists of face
  corners. Each is also a `Shell` satisfying Definition 5.11.
* Theorems 5.10 and 5.13 take any complex of Definition 4.2 with largest cell
  dimension two whose realization, as a subspace, is the surface. The cells
  need no attaching maps, and the ambient space is arbitrary. A surface
  with boundary is meant as in Definition 4.6. `Winding S` is the group of
  continuous maps from `S` to the circle modulo those with a continuous
  angle. Removing the open faces leaves the graph of vertices and edges,
  where its rank is e − v + 1; filling all face centers
  but one lowers the rank by f − 1. Neither the peeling of 5.10 nor the
  common subdivision of 5.13 is used, so the records for these steps
  (`p104_l07_faces`, `p110_l26_refinement`, `p111_l15`) keep their own status.
* `Normal` records an orientation bit (`true` for nonorientable), genus and
  number of removed discs. The untwisted genus-zero case starts from the
  sphere. Genus formulas use rationals to avoid truncation. `BoundaryParam`
  gives an embedding of a finite disjoint union of circles onto the intrinsic
  boundary. Capping uses the actual seam quotient; its cell presentation
  must be supplied separately. Closed triangulation counts require at least
  one triangle as in Definition 4.9 and use only vertices in the triangles.
  For the sphere in Exercise 5.15, a second triangle misses some vertex
  of the first, so an edge through that vertex forces a third triangle.
  Double counting forces an even face count. The radial tetrahedron
  realizes equality without assuming invariance of the Euler number.
* For the torus parts of Exercise 5.15 a twist is measured by square
  roots. Each circle coordinate, as a function to ℂ without zeros, has a
  square root on every triangle but none on the whole torus, and neither
  has their product. Comparing the roots at the corners gives two
  independent bits on the edges, hence $v+f+2\le e+2$, that is
  $v+f\le e$. This is the same count as for the projective plane below.
* Exercise 5.10 asks to classify again with the results of 5.4. Each
  record states the counts of the realized presentation, excludes every
  other closed `Normal` form with these values, and repeats the named
  space from Exercise 4.16 or 4.17. It does not use the general
  Theorem 5.14. Corner classes are counted by `Vertices`.
* The remark in Exercise 5.16 that the eight-vertex Klein bottle is not
  unique means up to renaming the vertices: no bijection of the vertices
  carries one list of triangles to the other.
* Exercise 5.18 uses the dual of the eight-vertex triangulation. A country
  is the set where one barycentric weight is strictly largest. Two
  countries are joined in `contacts` exactly when an arc lies in both
  closures, so the colors are forced by borders and not by corners alone.
* For the projective parts of Exercise 5.15 the supplied proof uses
  the later antipodal cover rather than assuming Euler invariance. Lift
  each triangle and compare its corners with fixed lifts of the vertices.
  The sum modulo two of the two corner signs on an edge is independent
  of the triangle. These edge signs sum to zero around every face, but
  cannot come from global vertex signs: adjusting the lifts would give
  a section, contradicting the half-turn loop of Chapter 7. Vertex signs
  contribute $v-1$ independent bits and this obstruction contributes one.
  Toggling edges along a dual path prescribes the face parities at all
  but the initial face, contributing $f-1$ more. Thus $v+f-1\le e$.
  Now $3f=2e$ and the simple graph bound exclude four and five vertices.
* In Exercise 5.19 a country is the open region with a unique largest
  vertex weight. The straight segment to that vertex stays in the same
  triangle and breaks any ties. Thus closures cover the realization.
  On each side of a triangle the midpoint-to-center segment gives a
  nonconstant embedded arc in the two corresponding closures. The
  projective homeomorphism transports these regions and their borders.
* `RegionData` has connected vertex and country incidences. A singly
  occurring country boundary edge crossing a vertex cut must be accompanied
  by another such edge. Multiple borders between distinct countries give
  just one adjacency, and touching only at a vertex gives none. The coloring
  argument selects one representative per adjacent pair inside a country
  subset, then extends along a dual forest; it does not assume that deleting
  a country leaves a cellular embedding. `Seven.mapData` supplies a cyclic
  incidence witness with hexagonal boundaries. No surface realization is
  part of this structure. The Heawood number uses the natural floor of the
  larger real root on the surface range of Euler characteristics.
* A map on a surface `X` is a `DrawnMap X`: a finite list of polygons, each
  side label used at most twice, and a homeomorphism from the pasted polygons
  onto `X`. This is the book's own reading: "the countries can be regarded as
  polygons, the borders with other countries as edges" (p. 109, PDF 115), and
  a map on `S` "is represented by a complex K on S" (p. 110, PDF 116). That a
  map drawn in another way, for example with a ring-shaped country, can be
  put in this form is the separate open record `p115_l19`. A label used once
  is a stretch of the boundary of `X`, as needed for the band.
  `neighbors` joins two different countries that share a side; meeting at a
  vertex only does not count (p. 109).
* The book puts vertices "wherever three or more countries meet" (p. 109).
  `Meeting` expresses this: around every vertex there are three different
  countries, or the vertex is on the boundary. The upper bounds are proved without
  it, so they allow extra vertices and countries that border themselves. The
  sharp maps satisfy it. Theorems 5.22, 5.23 and Exercise 5.20 therefore
  state both versions.
* `p121_l12` (p. 115, PDF 121) is stated in the same two versions. The book cites
  Franklin (1934) without a proof, so the argument is supplied. In a map that
  needs seven colors and has the fewest sides, merging two neighbors, or two
  neighbors with a third country, leaves a map that six colors are enough
  for. A count of neighbors then leaves exactly seven countries, all meeting each
  other. A side that could be removed without losing an adjacency would
  give a smaller example. So there are seven hexagons with three at each
  vertex. A finite search, checked by the Lean kernel, shows that such
  hexagons can be turned over until every border is read in opposite
  directions. The surface is then orientable, so it is not the Klein
  bottle.
* `lemma_5_20_corrected` (p. 110, PDF 116) takes the average `2e/f` over all
  maps with at least three corners at each vertex (`Trivalent`), the condition
  of p. 109 (PDF 115). Without it the printed hypothesis holds on no nonempty
  surface (`lemma_5_20_unbounded`), so the printed lemma is true only because
  it says nothing. `lemma_5_20_counterexample` is therefore about the lemma
  with the vertex condition, on a surface in two pieces. The proof does not
  follow the printed induction, which contracts a country (Figure 5.29, still
  open). It uses the classification: for each type of surface one map shows how
  large `N` must be, and the color bounds already proved are at most that.
  The empty surface has no countries and is left out.
* A `PlaneMap` is a pile with one inner point of one country removed and a
  homeomorphism from the rest onto the plane. That country is the "sort of
  ocean surrounding the other countries" on p. 110 (PDF 116), and it is
  colored like the others. A plane map whose outside is left uncolored has
  one country less to color, so the upper bounds cover it too.

* For `p096_l07` (p. 90, PDF 96) a standard surface is the pasted polygon
  `Pasted [a.word]` of a `Normal` form `a` without holes: two sides folded
  together for the sphere, the handle word or the crosscap word. The theorem
  says that two of these are homeomorphic only for equal forms. Orientability
  of a triangulation is `Directed`, a consistent direction of its triangles.
* `Differences.Classes X K` consists of functions `s x y` that agree near the
  diagonal with a difference `g y - g x`, modulo the global differences. It is
  a helper invariant, not one of the book's homology groups. Its dimension is
  counted on a triangulation and on the standard polygons, which gives the
  Euler number without the cellular theory of Chapter 8.

## Chapter 6

* At p. 117 (PDF 123:25–29), distinguish the attaching parameter
  from the image. With no identifications except possibly at the ends,
  the image is an interval or a circle by the Chapter 4 quotient test.
  The two ends still contribute with opposite signs in the latter case.
* `Chain I` is `I →₀ ℤ`, free on the cells of one degree. In examples we
  also use products of integral coordinates, with `Null` the zero module.
  `atom i` has coefficient one. For `Chapter05.Links`, the `false` port
  is initial and `true` terminal. A positive occurrence follows that
  direction. `rim` sums signed occurrences, not distinct labels. `Walk`
  checks successive ports; an arbitrary chain need not be a single walk.
  `CutBottle` orders the five edges alphabetically and the tiles left,
  upper, lower. The Exercise 6.6 repairs use that diagram only as a
  possible intended reference, not as a correction established by the scan.
* Simplex coordinates use one inherited vertex order. The permutation
  sign compares other orientations with this reference. The alternating
  deletion proof works on the larger free group of lists, hence also on
  chains of ordered faces. The empty list occurs internally; the actual
  differential out of degree zero is zero, not an augmentation.
* `Homologous b` tests membership of a difference in the image of the
  incoming map `b`. With outgoing `d`, `Homology d b` quotients `ker d`
  by the pullback of `range b` to that kernel. `Computes d b G` includes
  the square-zero proof as well as existence of an integral linear
  equivalence to `G`. `Answer d b T M B` gives degrees 2, 1, 0 in that
  order. Torsion stays in the quotient (`ZMod`), not in the coefficients.
  `Betti` uses `Module.finrank ℤ`, not a count of generators.
* Disjoint cells use sum types and product coordinates. For one-point
  unions `Option V` distinguishes the common vertex. Recording the total
  and the coefficients on `V` is invertible. Tree attachments use root
  paths as edge coordinates; the corresponding reduced differential is
  the identity. `Sides` uses the sign of the first incidence as the
  reference on each edge and records whether the other one agrees.
  Coherence of this signed system is not defined by a geometric band test;
  for triangulated closed surfaces `p143_l04` proves that they agree.
* `p143_l04` (p. 137, PDF 143:4–6) belongs to the proof of Theorem 6.20, so
  the surface is compact and connected without boundary. That proof assumes a
  triangulation (p. 136, PDF 142). The theorem holds for each finite one.
* `theorem_6_20_corrected` computes H₂ from any finite triangulation, and
  includes that one exists. Invariance under other complexes is the separate
  record `p145_l07`.
* `closedDisc` uses the Euclidean metric. Compactifying its interior by
  one point models the collapsed rim. `TripleSeam.Space` uses three
  sectors with the same base and cyclic radial identifications. Its
  chart obstruction uses only a small two-sheet disc and a third arc;
  the calculation for its attaching degree is separate. Other named
  examples compute the indicated cellular presentations, not singular
  homology or an implicit theorem of invariance under changing cells.
* In `figure_6_29` (p. 140, PDF 146:11–15) the two tangent shells
  have one common vertex in the first two pictures. The loop lies on
  the other component in the first, at the common vertex in the second.
  In the third, an arc between the two marks on one shell occurs twice
  with opposite signs on the face boundary. In the fourth, take the
  central crossing as root and ignore bends of degree two. There are
  two horizontal edges to the shells and 2, 4, 8 and 16 edges at the
  successive fork levels. In both tree cases the reduced incidence is
  identity minus the parent map, whose fourth power vanishes. The first
  four powers starting at the identity therefore give the inverse.
* For `p146_l18` (p. 140, PDF 146:17–20), `ProjectiveWedge p` is the
  union of the two coordinate copies in the product, meeting at `(p,1)`.
  Both copies meet every neighborhood there away from the joint. Removing
  the joint separates them, whereas a punctured plane is path connected.
  The common chain calculation remains `p146_l16`.
* In Exercise 6.16 the invariants are the Euler number and the second
  Betti number. For a triangle list the top boundary is `faceBoundary`;
  for a polygon with one face it is `polygonBoundary`, the vector of
  signed side counts. The closed `Normal` forms with these two values are
  then unique, and the space itself is named by Chapter 4.
* `homology_names_surface` uses the groups computed from the triangles, edges
  and vertices of a triangulation. Only their ranks enter: the second group
  decides orientability and the alternating sum gives the Euler number.

## Chapter 7

* `Cellular` uses equality of the image of each open cell with a target
  open cell, not merely containment in a skeleton. The ambient spaces are
  the realizations. A `Route` records a destination and a sign per cell;
  equal dimensions give a signed column and a dimension drop gives zero.
  Composition multiplies these signs. The routing data alone do not prove
  that the boundary squares commute.
* `Supports.face` gives the vertices of the unique open simplex containing
  a point. `Realized` ensures compact closed simplices and identifies the
  closure order with inclusion. The combinatorial action only depends on
  the vertex map, not on a choice of interior parametrization. `Alternating`
  imposes adjacent transposition and repeated-vertex relations on integral
  words. The degree-$k$ group is spanned by supported words of length
  $k+1$. The outgoing differential at zero is zero.
* `System` gives all degrees, `Window` the two differentials at one
  degree and `Arrow` the commuting maps there. `Arrow.onH` acts on the
  Chapter 6 quotient. `Reads` gives a surjective coordinate on cycles with
  kernel precisely the boundaries. `Carries` checks both sets of coordinates,
  preservation of cycles and the formula for the induced action. The
  coordinates outside the cycle group need not be canonical.
* Square coordinates follow cyclic boundary order. On the two-sheet torus
  the doubled geometric factor is second in the product but first in the
  ordered loop basis. The Klein projection reverses the transverse
  coordinate on the other sheet. The sphere faces have the same equatorial
  boundary, so their **difference** is the top generator. The strip for
  the band retraction is cut along its middle; the cylinder cover uses
  paired lifts of the three edges of the unsplit band. The integer
  subdivision of the line and its product with a circle use finitely
  supported chains, not infinite chains or finite complexes.
* `ManifoldCover` uses connected components of inverse images. On manifolds
  the component charts give `IsCoveringMap`. The latter allows empty fibers;
  a nonempty total space and preconnected base suffice for surjectivity.
  The empty example tests only the bare definition, not the restriction
  to nonempty triangulations. `Double` and the other explicit projections
  use even coverings, including for spaces with boundary. Geometric
  projections and chain matrices are recorded separately.
* `p172_l22_homotopy` (p. 166, PDF 172:22–23) takes the loop reading
  literally on `Sky`. It transports a based contraction through
  `globeCoordinates`; the separate obstruction to lifting the projected
  equatorial half-turn does not supply this contraction.
* A `Cut` supplies open body and collar charts. `none` marks lower lips;
  `some i` marks upper lips, where the sheet permutation for cut `i` is
  applied. Labels in `Fin n` are shifted down by one. `Cut.Linked`
  requires a connected body and preconnected subsets joining the lips
  in the collars. `HandleCuts` supplies this on the two-handled polygon,
  which is a connected sum of two tori (`figure_4_27`). In each handle the
  chord joining the midpoints of two sides with the same label closes up to
  a circle; the upper lip is the side away from the center. Nothing is
  claimed about the position of the circles relative to the gluing circle
  of the sum.
  The Euler lift uses a chart containing each **closed** base cell.
  For the refinement assumed on p. 167 (PDF 173:13–16), `SmallCells`
  uses the later open-star bound on the given compact `Frame`. In the
  next subdivision, all members of a flag contain its least member.
  Each subflag therefore lies in the old open star of a common vertex.
  Openness of the new stars keeps every limit supported on the flag.
  A connected lifted cell touching a face determines its sheet on that
  chart, giving the frontier relation. This yields `CellEuler` for that
  pair of decompositions, not a classification by Euler characteristic.
* `theorem_7_19` has no such restriction. The open faces, edges and vertices
  of any finite two-complex on the base lift to n copies each, and the count
  is compared with the given complex upstairs by the argument of Theorem
  5.13. Compactness of both surfaces is a hypothesis.
* In Exercise 7.11(2) the base has a finite triangulation. The book says so
  for all coverings: on p. 162 (PDF 168), below Figure 7.16, it considers "in
  this text" only coverings where both spaces are triangulable complexes. A
  base covered by the sphere is compact, so its triangulation is finite.
* That convention does not make coverings finite, since Exercises 7.6 and
  7.12 use infinite ones. Theorem `exercise_7_11_3` treats compact covering
  spaces, connected or not; the record stays open for the noncompact ones.
* Theorem `p173_l09` (p. 167, PDF 173) is about surfaces in the sense of
  Definition 4.6, with boundary or without, and uses no triangulation or
  compactness. Nonorientable has the meaning of Definition 4.7: the surface
  contains a Möbius band. The points of the cover are the points of the surface
  together with one of two local orientations, and the sign that compares two
  embedded discs is the degree of one in the other. Definition 7.15 speaks of
  manifolds without boundary, so for a surface with boundary the theorem gives
  a covering with exactly two points over each point (`Double`), as in
  Example 7.18.
* `p173_l09_triangulated` is the closed case with a finite triangulation. There
  nonorientable means that no choice of directions for the triangles is
  consistent along the edges, which is equivalent to an embedded twisted band
  (`p143_l04`), and the theorem also counts the handles of the cover.

## Chapter 8

* `PlaneChain` uses Chapter 7's three-term windows. For a face cut, the
  old face coordinate now denotes the sum of both pieces; one piece gives
  the additional generator. For an edge cut, the old edge denotes the
  entire subdivided path in every incidence. `Expansion` describes a
  change of bases with the extra generators paired by unit incidence.
  It is not an assumption that all geometric subdivisions admit such
  bases. `Same` and `Iso` compare groups, not attaching spaces.
* `Frame X` encodes finite geometric simplicial data by continuous,
  nonnegative barycentric coordinates summing to one. They separate points,
  every vertex is used, and all convex combinations on a face occur.
  Actual finite realizations carry the compact topology (`CompactSpace`
  where needed). `support` forgets weights to Chapter 7's `Supports`.
  `Approximates` uses the entire open star at every vertex, not just the
  vertex point. The separate affine realization sums weights over fibers
  and maps open strata onto open strata, allowing collapsed simplices.
* `sd` keeps the same space. Its vertices are the nonempty old faces,
  and its active sets are flags. For a face of size $m$ the weight is
  $m$ times the positive part of its smallest coordinate minus the largest
  outside coordinate (zero if none). The resulting layers recover the
  old coordinates by averaging. Vertex positions may be in any real normed
  space; the approximation argument uses the original coordinate embedding.
  Mesh is zero for an empty complex. The equilateral calculation uses
  the Euclidean metric, not the sup norm of a product.
* In Figure 8.3 an incident mask denotes a whole **open** stratum. For
  Figure 8.6 use one perimeter with two triangulations: the three original
  labels are $A,B,C$ in order, and the pairs $AB,BC,CA$ label $F',E',D'$.
  Thus the map is identity on the parameter space, not on the coarse
  simplicial structure.
* Alternating chains are graded internally by word length. The empty
  word handles coning at vertices; homology uses the unaugmented degree-zero
  boundary. `Carrier` contracts chains inside each assigned face family.
  Applied to flags and to the two composites with a vertex projection, it
  gives the subdivision map and inverse on homology. `definition_8_12`
  uses that particular transport. Depth comparisons lift both choices to
  the larger depth. Composition first matches the middle triangulation.
* On pp. 179–180 (PDF 185:18–186:3), `Staircase.triangulation` uses time
  first, with `true` for the top. Cut the ordered weight intervals at
  time $t$: the lengths before the cut are the top weights, and the rest
  are the bottom weights. Their sums recover time and base coordinates.
  This realizes exactly the faces on one base simplex with every top
  index at most every bottom index. Equal indices allow a split pivot.
* `Action` is the linear part of a chain function. `ChainHomotopic` is its
  algebraic cylinder condition; `ChainFunctionHomotopy` includes continuous
  maps and their endpoint restrictions as well. The product orientation
  has boundary upper minus lower minus the prism of the boundary. With
  alternating deletion starting positive, the printed top-prefix formula
  needs a global minus sign for this orientation. The degree-$k$ identity
  uses $dG_k+G_{k-1}d$ with only $dG_0$ at zero. Only on cycles does the
  second term automatically disappear.

## Chapter 9

* Use joint continuity, with time first in `ContinuousMap.Homotopy`.
  `p190_l22` interchanges the factors. Separate continuity is weaker.
  The chapter assumes Hausdorff spaces; the drafts omit that assumption
  when a proof works for all spaces. Both connected-space counterexamples
  explicitly retain it. `DeformationRetract` only requires the retraction
  law and a homotopy of the ambient composite to the identity, not a
  relative homotopy throughout.
* For arbitrary spaces the coefficients of singular homology are the
  integral module over itself. For finite realizations, `Slices` uses the
  actual `induced` maps of Chapter 8: a single star selection works on
  a neighborhood of each time, and uniqueness across depths makes the
  action locally constant. The product argument on p. 186 (PDF 192:9–25)
  uses `FullFace` to preserve both the coordinates and the exact support
  of each end under subdivision. `EndChains` cones over each ordered
  prism and compares the two orders of inclusion and vertex projection
  by contiguity. The subdivision inverse then transports this homotopy
  to the next depth. Neither argument identifies singular homology
  with Chapter 6 cellular quotients.
* The tree uses one coordinate per arm or twig. The symmetric square
  has midline coordinate zero; in the Chapter 3 cylinder parameter the
  same level is $1/2$. The twisted band contracts in its rotating fiber
  rather than by choosing an angle globally. For the sphere, orthogonal
  projection transports a nonzero tangent field between nearby slices;
  compactness gives a uniform time neighborhood. This supplies an
  independent obstruction using Chapter 1, separate from the comparison
  of the two cellular second groups.
* Exercise 9.2 uses the Chapter 1 stroke conventions. The rank is
  computed from integral incidence, not from an assumed equivalence of
  spaces. The classification (`exercise_9_2`) contracts a spanning tree of
  each outline, leaving a bouquet of zero, one or two loops. Bouquets with
  different numbers of loops are told apart by their circle-valued maps,
  counted up to maps with a continuous angle. The book leaves the method
  open. For the house use three outer circles and the four passage
  rims as cycle coordinates, with three further independent vertex
  differences in rooted coordinates. The seven sheets are two outer
  walls, two passage walls, roof, divider and floor. Opposite ends of
  each vertical wall carry opposite signs; inner rims are subtracted
  from the outer rim of each horizontal sheet. This is a cellular
  presentation calculation, not a claim of contractibility. For the
  filled torus use product cells: the meridian is filled, the boundary
  torus bounds the volume and the longitudinal edge survives.
* In Exercise 9.6 a standard surface is any space homeomorphic to the
  standard polygon with its sides glued. The result is a homotopy
  equivalence with a bouquet and equality of the singular groups. The ranks
  are then those of the cellular chain complex of the bouquet, as in 9.5.
* The punctured square has the maximum norm. Its radial homotopy fixes
  the boundary and descends through a quotient identifying points only
  there. The torus bouquet consists of the coordinate circles through
  $(1,1)$; translation changes the puncture. The singular isomorphism
  to the bouquet and the one-vertex cellular calculation are separate
  conclusions. For the other polygon words the spine calculation uses
  an edge per pair and one vertex. `exercise_9_6_handles` and
  `exercise_9_6_crosscaps` identify the glued rim with this graph.
* A path product `p.trans q` runs `p` first. Categorical endomorphisms
  multiply in the reverse order, so `LoopGroup` takes the opposite of
  `FundamentalGroup`. `p201_l10` records the convention on classes.
  The associator moves the two junctions linearly. Noncommutativity is
  witnessed using the covering of unordered triples of distinct complex
  numbers by ordered triples. The connector is part of the change-of-base
  construction; no canonical choice is implied.
* The spiral is the graph of $r \mapsto \exp(i/r)$ for $r>0$, with
  the circle at zero adjoined in the product topology. An angular lift
  prevents a based loop on the graph from reaching that circle. Projection
  onto the angle splits the circle inclusion, and circle loop classes
  commute by comparison with pointwise multiplication. Thus even the
  abelianized groups at the two marked points disagree. That refutes 9.17
  without a homology calculation. For the remark after it (p. 197, PDF
  203:34–35) `p203_l34_h1_counterexample` also shows that the first homology
  group of this space is not zero.
* `theorem_9_17_corrected` is about integral singular homology, which the
  book names on p. 197 as the extension to spaces that are not complexes. It
  says nothing about the cellular groups of Chapter 6. Singular one-chains are
  taken modulo boundaries of singular triangles (`Reduced`); homology classes
  embed there by `reduce`. The theorem gives an isomorphism that sends the
  class of a loop to the loop itself as a one-simplex (`mark (arc p)`). Any
  point can be the base point.
* The three-sphere is the Euclidean unit sphere in four dimensions.
  Two stereographic charts with path-connected intersection allow
  replacement of a loop prefix at each change of chart. `roundSphereLoops`
  gives this argument for every sphere of dimension at least two. This proves
  triviality of its own group, not recognition of arbitrary manifolds.
  Higher-dimensional recognition refers to topological homotopy spheres;
  historical research-status remarks are not present-day assertions.

* In `p203_l22` (p. 197, PDF 203:22–26) the standard surfaces are the
  polygons of `p096_l07`. Their homology is that of the complex with one face
  and one vertex, and the sphere is given no edge. `groups_name_polygon` takes the
  first and second groups; the group in degree zero is always infinite cyclic.
  `loops_identify_surface` extends the statement for the fundamental group to
  all triangulated closed connected surfaces.
* `p204_l08_corrected` (p. 198, PDF 204:6–8) takes H₁ from the edges and triangles of
  a finite triangulation, as Chapter 6 does for a complex. The surface is not
  assumed to be triangulated: the theorem includes that such a triangulation
  exists, and it holds for each one.

## Chapter 10

* `Solid n` and `Skin n` are the closed unit ball and its rim in an
  ambient space of dimension $n$. In particular the book's $S^n$ is
  `Skin (n+1)`. The origin is deleted only for the radial retraction.
  The fixed-point proof uses a simplex with one slack coordinate. If
  there is no fixed point, label each subdivided star by a decreasing
  coordinate. The resulting chain map preserves every original face,
  hence fixes the top word, whereas a nondegenerate image would force
  every coordinate to decrease at once. Retraction impossibility then
  follows by negation, independently of the degree-zero homology issue.
  In the geometric ray proof the selected intersection is at or beyond
  the argument of the self-map, not the ray origin.
* The sheet is a compact convex planar region with interior and the
  placement is continuous; vertical projection stays in the region.
  The scalp analogy uses the Chapter 1 disk model: the projected field
  either vanishes or points strictly radially inward somewhere on the
  rim. These are mathematical idealizations, not empirical assertions.
* `Globe` uses the Chapter 1 complex horizontal coordinate and real
  height. Its antipode is `opposite`; planar negation acts on `ℂ`.
  Lifting an equatorial argument via a cap avoids assuming equivariant
  cellular approximation. On the two-arc chain model, boundary
  coefficients determine winding parity after projection. Surjectivity
  alone does not determine a loop class.
* In Figure 10.6 (`p210_l02`, p. 204, PDF 210:2–4), the positive
  half-turn and its antipode omit their endpoints. Squaring identifies
  their common projected image with the rim minus the vertex. The open
  hemispheres use the open disc, and `north` attaches along `equator`.
  This is the open-cell image criterion, not a choice of chain signs.
* In Figure 10.14 (pp. 211–212, PDF 217:26–218:3), `RoundExterior`
  excludes the closed ball. Interpolating the loop radii to the
  basepoint radius while contracting the directions keeps both ends
  fixed and never puts a point on the excluded unit sphere.
* `Plane` is a unit normal and signed offset. The two strict sides use
  restricted Lebesgue measure; the intervening plane is null. Increasing
  the offset by the radius times the distance between normals contains
  the previous cut inside the bounding ball. This controls the least
  bisector continuously. The opposite normal supplies the other
  endpoint; their midpoint bisects and reverses exactly. Normalized
  sweep time $s$ corresponds to offset $R-2Rs$. No uniqueness of a
  median or positivity of any of the three volumes is assumed.
* Polygonal parity uses finitely many crossing parameters on a fixed
  transverse line. For `p214_l23` (pp. 208–209, PDF 214:23–215:4), the
  set of crossings ahead identifies each interval, not just its parity.
  A line missing the polygon has one unbounded component, not two.
  The snowflake starts at index one, with directed edges and outward
  equilateral bumps. Ambient straightening gives both complementary
  components and their closures (`p217_l05`). Theorem 10.16 supplies such a
  straightening for every Jordan curve, as stated in `p217_l05_curves`.
* Theorem 10.16 (p. 211, PDF 217:2–4) takes any homeomorphism from the circle
  onto a subset of the plane. The proof fills the curve first: the round
  disc and the inside of the curve are cut into matching tiles bounded by
  Jordan curves, whose diameters tend to zero on both sides. The outside
  follows by inversion at an inner point.
* Theorem 10.14 (p. 208, PDF 214) is proved for every planar set
  homeomorphic to the circle, not only for the polygons treated in the
  book. `separates C A B` says that `A` and `B` are the unbounded and the
  bounded component of the complement and that there are no others. It says
  nothing about boundaries, and neither does the printed theorem. That `C`
  is the boundary of both sides is an addition of ours, proved separately
  as `jordan_boundary`. The proof of 10.14 follows logarithms of zero-free
  functions around the curve instead of detours.
* Theorem 10.15 (p. 210, PDF 216:18–23) is proved for every subset of n-space
  homeomorphic to the unit sphere in n-space, with n at least two (Errata
  Kinsey-006). `Divides S A B` says that `A` and `B` are the unbounded and the
  bounded component and that there are no others; it says nothing about boundaries.
  The proof uses singular chains on subsets of one space. A chain is a
  finite sum of maps from a simplex, and `Cyc`, `Bounds` and `Clear` are the reduced
  cycles, the boundaries and the vanishing of the reduced group of an open set.
  Subdivision gives the exact sequence for two open sets
  (`Chapter09/Cycles.lean`), and the sphere is built up from its hemispheres.
* The Klein bottle and the projective plane (pp. 67 and 71, PDF 73 and 77) are
  not in three-space in the strong sense that no continuous map is one-to-one.
  The proof works in the three-sphere. A cycle around the rim of a twisted band
  is twice a cycle around its middle, up to a boundary. The Klein bottle is two such bands
  with a common rim, and the projective plane is a band and a disc. In both cases
  the rim is a knot whose first group has one free generator, and the generator
  would be even.
* A `SimplePolygon` (pp. 208–210, PDF 214–216) is a cyclic list of at least
  three distinct corners whose distinct sides meet only in shared corners.
  Its `trace` is shown to be an embedded circle. A ray is permitted
  (`Generic`) when the line containing it misses every corner. `crossings` counts points, not sides. `Inside` and `Outside`
  are defined by parity, as in the book. That each is connected comes from
  the general Theorem 10.14 and not from the detours below.
* `figure_10_10` and `figure_10_11` (pp. 209–210, PDF 215–216) move every side
  of the polygon by the same small distance, which gives a `ParallelCopy`. A
  `Detour` leaves the segment shortly before a given piece, runs along that
  copy and comes back shortly after the piece, always on the chosen side. In
  Figure 10.10 the line misses every corner and the pieces are the sections
  on the other side. In Figure 10.11 a piece may be one corner, a whole edge or
  a longer part. One copy serves all pieces at once. Which side a copy lies
  on is read from the general Theorem 10.14 and `jordan_boundary`, so these
  two results explain the book's pictures but don't give a second proof
  of the theorem.
* The snowflake (p. 210, PDF 216) is the uniform limit of parametrizations
  of the stages `p216_l09 (n+1)`. Every stage and the limit run through each
  quarter of an edge in a quarter of its time. Injectivity of the limit
  comes from triangles containing the pieces, which meet only at the
  prescribed corners.
* The ball charts (p. 134, PDF 140:2–4; p. 212, PDF 218:11–12) use a
  convex closed half-ball and a reflection moving the center of its flat
  face to a prescribed rim point. To see why it cannot also have a full
  chart, take a closed unit ball in full chart coordinates. In the
  half-ball move its interior toward a point above the flat face, keeping
  its rim fixed. Compactness keeps a sufficiently small move in the
  full chart. Normalizing there gives the retraction forbidden by 10.1. Cube
  coordinates use $2t-1$ on each unit interval. `Assembly` uses the
  equivalence relation generated by the listed seams. Paths and sight
  lines in the untwisted room are unfolded in units of one room width.
  Exercise 10.7 first assembles Klein-bottle slices and then uses a free
  involution on their product with a circle. In 10.9 each last seam has
  $z=-1$ on **both** sides. A small downward displacement fixed on the
  boundary of a hypothetical chart ball would yield a retraction. No
  ceiling-to-floor pairing is silently substituted.
* For Figures 10.17–10.20 the supplied proof unfolds the ball itself
  rather than invoking the general ambient extension theorem. Lengths
  are in room widths. The radius is below half a width and misses all
  faces not incident to the center. `RoomSectors.AssemblyAt` tracks
  every lift to the cube, including the bounding sphere. Each endpoint
  forces one inward sign; on the sphere these inequalities cut out
  hemispheres, lunes or spherical triangles. Adjacent pieces agree on
  the plane of each changed sign.
* `Census` works with endpoint flags, including two for each loop, and
  one outgoing polygon side per raw corner of a vertex link. The face
  and side pairings are fixed-point-free involutions; count one member
  of each orbit using a finite enumeration. The numerical Euler results
  take shell and link hypotheses explicitly. They do not assert that
  every geometric gluing supplies those hypotheses. The pseudomanifold
  incidence conditions use reflexive containment for purity and distinct
  solids at a common face; nonorientability here uses the book's
  Klein-bottle criterion, not a general comparison with orientation covers.
* `figure_10_21` (pp. 216–217, PDF 222–223) takes the parts of
  the cube within distance r of the four corners P₁–P₄, for any r below half
  an edge. The frontier of their image is a projective plane. That the vertex has no
  ball neighborhood is proved separately: near it the space is a cone with an
  antipodal identification, and removing the vertex would leave a small punctured
  neighborhood with a nontrivial two-fold cover.
  Definition 10.20 asks for two different solids at each square. With the whole cube as the
  only solid every square lies on one solid, twice. So the
  theorem first cuts the cube by its three middle squares into eight cubes.

## Chapter 11

* `figure_11_17` (p. 233, PDF 239) compares the unit sphere with the surfaces of
  one regular tetrahedron and one cube. Diffeomorphic has the meaning of
  Definition 11.12, smoothness in the surrounding space both ways. A corner is
  a point where every smooth curve in the surface has velocity zero.
* `p230_l27` (p. 224, PDF 230:27–30) says that the bounded component of the
  complement of a Jordan curve, together with the curve, is a disc. It is
  proved with Theorem 10.16 in `Chapter10/Schoenflies.lean`.
* `VectorFieldOn` uses the ambient dimension, not the dimension of the
  domain. `IsolatedZeros` concerns the zero set in the relative topology.
  In plane coordinates `Plot` keeps the base and tip at **every** point;
  `Through` gives initial data and a directed solution on a neighborhood
  of time zero. These are portraits, not assertions of complete flows.
  The last two fields of 11.2 use a cubic first integral and a local
  linear system for a quotient. A continuous field can branch even away
  from zeros. The existence and uniqueness repairs use local C¹ data.
* `LevelField` rotates the gradient to $(F_y,-F_x)$. `Induces` requires a
  differentiable potential. Differentiation along a contour is local;
  the slope formula assumes both denominators nonzero. One level may
  contain several trajectories. The field in 11.2 and the height in
  11.5 agree; the first component in the 11.4 caption has the opposite
  sign. The island sketches specify height functions, with sea level
  zero. The two-lake example reflects a quartic depression on a cap;
  the dry saddles and the wet critical points are distinguished.
* `Sphere n` is `Skin (n+1)`. `Degree` uses a common integral coordinate
  on top **singular** homology; changing that coordinate has no effect.
  Its existence and the comparison with the alternating simplex boundary
  are not assumed as theorems.
* `complexDegree K e f` is the same construction on top simplicial homology
  of a triangulation `K` of the sphere, with the induced maps of Chapter 8
  and a coordinate `e`. Here the coordinate exists (`p230_l40`), and neither
  `K` nor `e` affects the degree. Theorem 11.4, Exercise 11.9, Theorem 11.15
  and the comparison with winding use this version, as the book does when it
  chooses a complex for the sphere. They are computed on the octahedral
  sphere, whose vertices are the signed unit vectors. Figure 11.8 realizes the
  simplex that the book uses for the same sign.
* Ordinary $H_0(S^0)$ is not cyclic. The
  winding construction uses a closed $(n+1)$-ball with an oriented
  $n$-sphere rim. Transporting the rim parametrization is essential in
  11.10. Index on a chosen disc requires an interior zero and no other
  zero, including on the rim.
* `rimWinding v d u` is the winding of `v` on the boundary of a set `D`, for
  `d` from the closed ball to `D` and `u` from the sphere to itself. It is
  computed with `complexDegree`. `orientation d u` is the winding of the field
  that points away from the centre of `D`. It is always 1 or −1, and every disc
  has boundary charts with either value (`both_orientations`). `IndexDisc v x D`
  says that `D` is a neighborhood of `x` with no zero of `v` but `x`. Theorem
  11.10 (p. 230) and the independence of the index (p. 228) are stated with
  these, for discs of the same orientation. Two limits come from the book's own
  definitions: dimension one is left out because the degree of a map of $S^0$ is
  not defined, and a zero on the boundary is excluded because the winding there
  needs $v\neq 0$.
* In `figure_11_14` and `p237_l03` the edge `A x` meets the disc `P x` and the
  boundary of `D` in one end point each. `Tubing` says the same of solid tubes, which
  meet them in balls of one dimension less. The printed region $D'$ for the
  tubes is disconnected (Errata Kinsey-058); `leftover` removes the whole tubes.
* An island (pp. 231–232) is a set `D` with a homeomorphism from the closed
  disc; `p230_l27` gives one for any coast. `flow h` is the field
  $(\partial h/\partial y,-\partial h/\partial x)$. The height has continuous first
  derivatives that are not both zero on the coast (Errata Kinsey-047), and the
  critical points are isolated, as the book asks whenever it uses an index.
  Windings are compared with `orientation d u`, so they are 1 for a
  counterclockwise coast. Peaks and pits are local maxima and minima, with no
  condition on second derivatives. At a `Pass` the height is a saddle
  $a^2-b^2$ after a homeomorphic change of the plane near the point, which is the
  contour picture of Figure 11.16.
* In Exercise 11.17 the lakes are finitely many disjoint closed discs inside
  the island, and each shore is a regular level curve at its own height. The
  height is used only on the land, and critical points are counted there.
* A `Window` is a smooth chart defined on a whole plane. `W.pull v` is a tangent
  field read in the chart, with the frame changed by the derivative, and `site h v p`
  is its index at `p` in some chart; `p241_l07` says that the chart does not
  matter. As in Chapter 11.1 the dimension is at least two.
* Theorem 11.17 (p. 236) assumes that the surface is compact. The Euler number on
  the right is defined for finite complexes only (Definition 5.9, p. 97), and the
  sum on the left is finite by Exercise 11.19 (p. 236), which asks for
  compactness. The surface need not be connected. The proof does not follow the
  book's cases: it deforms one field into another in charts, and compares with
  the field of Figure 11.26.
* Exercises 11.21 and 11.22 (p. 240) ask for a proof by surgery. Their records
  hold the statement to be proved, for every smooth surface that is such a sum;
  the proof is by Theorem 11.17 and not by surgery. The surgery itself is in
  Figures 11.23 to 11.25, for one handle.
* In Figures 11.23 to 11.25 (pp. 238–240) the torus and the Klein bottle are smooth
  surfaces `M` onto which the plane is rolled up by a smooth map with injective
  derivative: `RolledTorus` and `RolledKlein` ask for the identifications of the
  square and no others. `RolledTorus.torus` and `RolledKlein.klein` show that `M`
  is the torus of chapter 3 and the Klein bottle of Figure 4.21, and `torus_smooth`
  and `klein_smooth` give such surfaces. We do not show that every smooth surface
  homeomorphic to them has such a map; Exercises 11.21 and 11.22 cover the index
  sums of those without surgery.
* The capped surface is the unit sphere itself. `roll` winds the cylinder around
  it smoothly, `band` is the part between two heights, and the caps are the rest.
  `closing q` sews `band` back to `M`. The extended field has the same coordinates
  on `band` in `roll` as the old field has in `q`. `figure_11_23` proves that an
  extension exists, and the counts hold for every extension with isolated zeros.
* The sphere made of the two discs is again the unit sphere: `step` matches the
  upper cap with the upper half, and `SewnField` is the field there. That indices
  on a sphere add up to two comes from Theorem 11.17, as in `figure_11_22`. The
  clause `euler` of `IndexBalance` uses Theorem 11.17 to read the sum zero as the Euler
  number of any finite complex on `M`.
* In `figure_11_22` (p. 237) the winding on each side of the circle is read in the
  stereographic chart that maps this side to a round disc. The value two is
  derived from Theorem 11.17, while the book reads it from the figure.
* In `p243_l15` (p. 237) the projective plane is a smooth surface `M` with a local
  diffeomorphism from the sphere that identifies exactly the opposite points;
  `antipodal_plane` shows that `M` is the plane of Example 7.17, and
  `projective_smooth` gives such an `M`. The printed $\tilde v(x)=v(p(x))$
  is read with the inverse of the derivative of $p$, because the two vectors lie in
  different tangent planes.
* In Figure 11.26 (p. 240) the source, hyperbolic point and sink are exact linear
  models in suitable charts. The zeros inside the edges and triangles are the
  points with equal weights.
* Planar turns use a continuous logarithm along a positively traversed
  circuit, divided by $2\pi i$ after taking the endpoint difference.
  An edge contributes an integer after removal of the principal-log
  endpoint terms. These terms cancel on cycles. Oppositely traversed
  copies use opposite chain coefficients. The annulus and tiled-disc
  computations require compatible logarithms within each cut patch.
  Along the whole unit circle the number of turns equals `complexDegree` of
  the normalized field (`p230_l31`). Agreement with the singular degree
  model remains open.
* In the sector calculation `returning` means elliptic and `crossing`
  means hyperbolic, following the trajectory shapes rather than the
  conflicting labels in 11.12. The relative angle is the lifted arrow
  angle minus the polar angle, based at zero. Ray avoidance and sweep
  sign are explicit in `exercise_11_12_2_radial`, `exercise_11_12_3_returning` and
  `exercise_11_12_4_crossing`; `exercise_11_12_2`, `exercise_11_12_3` and
  `exercise_11_12_4` derive them from the flow lines. For the six diagrams the inputs after the focus are
  $(e,h)=(0,6),(2,0),(0,4),(4,0),(2,4)$. Numerical index identities
  do not establish the geometric hypotheses needed to apply them.
* A sector (p. 229, PDF 235, Figure 11.12) is a homeomorphic copy of one of the
  three drawings on the closed quadrant: lines running into the corner, loops from the
  corner back to it, or lines passing it. The drawn lines go to flow lines, all in
  their own direction or all reversed, possibly run at another speed and for a
  bounded time. Each sector has an angle below a full turn in the drawing.
  A sink is therefore cut into at least two parabolic sectors, which does not change
  the formula. One elliptic or hyperbolic sector all around cannot occur, because the
  index would not be a whole number.
* Exercise 11.12 (2)–(4) (p. 230, PDF 236) gives a sector a measure θ, so
  `SectorAt` bounds it by two straight rays; the change of angle is read along an arc
  of any small circle. Theorem 11.9 and Exercise 11.12 (5) mention no measure. There
  `Sectored` allows curved boundary lines: an open embedding of the plane takes the
  drawing with straight rays to a neighborhood of x and winds once counterclockwise
  around x.
* `theorem_11_9` asks for finitely many sectors of the three types. Exercise
  11.12 (5) states this condition (Errata Kinsey-061). With it, a center or a focus is
  excluded by the hypothesis itself.
* `figure_11_11` uses one explicit field for each picture, and draws the center with
  circles instead of ellipses. The remark that a slight perturbation turns a
  center into a focus is read as: arbitrarily small perturbations do. Not every small
  one does; changing only the speed keeps the center.
* Smoothness on Euclidean subsets means locally agreeing with ambient
  smooth extensions. The chart differential acts at the **parameter**;
  its range is compared with velocities of curves through the image.
  Open discs use the radial unit-ball diffeomorphism. At a cube edge
  or corner two independent coordinate extrema contradict injectivity
  of the derivative of a two-dimensional chart.
  The globe uses the complex horizontal coordinate and real height from
  Chapter 1. On the product torus, complex coefficients give components
  in the two angular directions. The disc extension preserves the actual
  rim vectors, not just their directions.
* Exercise 11.23 (p. 240, PDF 246:20–22) asks for examples, not a
  classification. Keep the earlier sine fields as partial calculations.
  The supplied examples use inverse sine near the two real points and
  freeze the coefficient at $-i$ on the far semicircle. `Model.carry`
  differentiates the actual parametrized torus curves. In a disc about
  each zero the coefficients are exactly the circle or saddle models
  of 11.2, or $z'=iz^2$. In the last case $1/z$ travels down a vertical
  line. Its inverse image satisfies $x=c(x^2+y^2)$: the circles are on
  either side of the vertical axis and tangent at the origin. For $c=0$
  the pole separates the two axial branches. Only portions in the
  coordinate disc represent local trajectories.
* The area basis in three coordinates is $dx\wedge dy$, $dz\wedge dx$,
  $dy\wedge dz$ in that order. The graded product uses a sign on odd
  degrees. Differentiable coefficients suffice for the first operation
  as an evaluation, but the result need not have differentiable
  coefficients. The square-zero calculations require C². Smooth forms
  on a manifold are compatible families of alternating forms on smooth
  plots. The additive exterior derivative respects pullback, and the
  exact subgroup in degree zero is zero.
* Integration uses explicit parametrizations with integrable pullbacks,
  not unsigned measures in place of forms. Cubical chains are finite
  integral combinations of smooth plots restricted to unit cubes.
  Face $i$ has coefficient $(-1)^i$ on the upper side and its negative
  on the lower side, counting from zero. The divergence formula on the
  parameter cube gives the signed boundary pairing. The closed and
  exact pairing results use this same chain model.
* Green's theorem (p. 244) says only "a region in the plane". `Green.Region` is
  the region inside one outer simple closed curve and outside finitely many
  disjoint ones within it. Each curve is differentiable off a countable set with
  bounded speed, so corners are allowed. `Counterclockwise` means winding number
  one inside, and `SimpleCurve.oriented` shows that each simple closed curve has
  exactly one such direction. The holes are run backwards, so that the region is
  on the left. The printed $Q_x-P_x$ fails even for a smooth field on a square
  (Errata Kinsey-008). `theorem_11_27_rectangle` needs less regularity.
* The book names the circulation and divergence theorems of "classical
  multivariable calculus" (p. 245) without stating them. We use the usual smooth
  forms. `OrientedSurface S ν` covers `S` by C² patches modelled on the half
  plane `x ≤ 0`, whose normal is a positive multiple of `ν`. The boundary line
  runs in the direction of `y`, so the surface is on its left. A `SurfaceAtlas`
  adds finitely many weights with sum one near `S`. `area` and `line` are the
  weighted sums of the integrals over the patches and their boundary lines, and
  they do not depend on the atlas. In `p251_l02_region` the boundary may have
  corners.
* `SmoothBoundary T` says that near each boundary point the solid `T` is one side of a
  C¹ graph over a coordinate plane. `Walls.flux` is the outward flux through
  these graphs, again with weights, and `Walls.integral` is the integral of
  the two-form with the outward orientation. Solids with corners are not covered
  here; for solids cut into smooth cubes, `theorem_11_26_cubical` gives the
  pairing of the form with the boundary chain.
* These theorems assume C¹ coefficients near the region, because a derivative
  that is only defined everywhere need not be integrable (Errata Kinsey-007).

## Appendix: groups

* `Group` and `CommGroup` use multiplicative notation. Integer and real
  addition, residue classes and the abelian presentations use additive
  notation. The singleton group is `ZMod 1`, **not** `ZMod 0`. The latter
  is infinite. The matrix example uses the units of the real two-by-two
  matrix ring. For Exercise A.6 the input is an ordinary function preserving
  products: identity preservation is proved before bundling it.
* `PresentedGroup` handles general word relations. In the abelian
  calculations `Presents x R` says that maps out of the group induce
  assignments satisfying `R`, and that each such assignment in **every**
  abelian target extends uniquely. This prevents a quotient with extra
  relations from serving as a solution. For two factors use a product
  with disjoint generator indices and combine maps by `coprod`. The
  finite-presentation convention agrees with `Module.Finite ℤ` since
  the integers are Noetherian. In A.11 the generator indices start at
  zero in alphabetical order; the two reductions prove the universal
  properties of the proposed groups before identifying any other model.
* Spanning in A.5(1) only requires a nonzero integer multiple of each
  element to lie in the integral span. A.5(2) uses the displayed
  coefficient condition, `LinearIndepOn ℤ id`. The element-only wording
  is insufficient: a singleton of order two passes it. The corrected
  test forbids any **nonzero coefficient** on a member in a relation
  with the others, including a multiple that vanishes. A rank basis is
  not a `Module.Basis`: its span can have a nontrivial torsion quotient.
  The quotient has rank zero, so counting the independent set agrees
  with `Module.finrank ℤ`, as used for Betti numbers in Chapter 6.
* Congruence and the quotient constructions work for every additive
  subgroup of an abelian group; finite generation in A.9 and Exercises
  A.7–A.8 is unnecessary there. For Theorem A.13 and Exercise A.10,
  A.6 defines the rank of the **source** only for finitely generated
  abelian groups. The target may be any group in additive notation:
  commutativity of its image follows from that of the source. There is
  no assertion about the number of generators of a nonabelian group.
  The structure theorem uses finitely supported integer functions and a
  finite direct sum of residues with positive prime-power moduli.
* Ordered coordinates are integer functions on `Fin n`. A column is
  an arbitrary representative of a generator image, not a canonical
  coordinate. `Represents` requires agreement after decoding columns;
  `MatrixOnRepresentatives` proves agreement after multiplying any
  input column. For A.13 both input and output factors remain in the
  specified order. Integer products are computed before reducing the
  cyclic output coordinates.
