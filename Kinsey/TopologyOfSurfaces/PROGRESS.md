# Topology of Surfaces — progress

Every script here is compiled by the [default build](../../BUILD.md), so
"drafted" below means written and compiled. `implemented`
counts original declarations with complete scripts; `referenced` counts
direct Mathlib notions. Counts include separately identified corrections
and counterexamples, not aliases or internal lemmas. `corrected` counts
printed statements that are wrong, have an entry in [errata.tex](errata.tex)
and have a proved corrected version. They are neither implemented nor open.
Statements whose corrected version is unproved stay open.

| Unit | PDF | Implemented | Referenced | Corrected | Open | Total | Exercises |
|---|---:|---:|---:|---:|---:|---:|---|
| Chapter01, §1.1 | 7–12 | 46 | 2 | 1 | 0 | 49 | 1/1 drafted |
| Chapter02, §§2.1–2.6 | 13–41 | 187 | 11 | 2 | 0 | 200 | 34/34 drafted |
| Chapter03, §§3.1–3.5 | 42–60 | 158 | 8 | 5 | 0 | 171 | 34/36 as printed, 2 repaired |
| Chapter04, §§4.1–4.5 | 61–95 | 207 | 0 | 5 | 10 | 222 | 19/21 fully drafted |
| Chapter05, §§5.1–5.5 | 96–121 | 179 | 1 | 6 | 14 | 200 | 19/20 fully drafted |
| Chapter06, §§6.1–6.4 | 122–149 | 158 | 4 | 8 | 7 | 177 | 17/18 fully drafted, 1 repaired |
| Chapter07, §§7.1–7.4 | 150–175 | 160 | 4 | 6 | 4 | 174 | 14/15 fully drafted, 1 partial |
| Chapter08, §§8.1–8.2 | 176–189 | 105 | 1 | 6 | 9 | 121 | 10/13 fully drafted, 1 repaired, 1 partial |
| Chapter09, §§9.1–9.2 | 190–204 | 112 | 13 | 6 | 5 | 136 | 13/13 fully drafted |
| Chapter10, §§10.1–10.3 | 205–226 | 116 | 2 | 6 | 11 | 135 | 9/9 fully drafted |
| Chapter11, §§11.1–11.4 | 227–252 | 246 | 4 | 12 | 1 | 263 | 24/25 drafted, 1 repaired |
| Appendix, groups | 253–261 | 107 | 11 | 1 | 0 | 119 | 13/13 drafted |
| Book | 7–261 | 1781 | 61 | 64 | 61 | 1967 | 207/218 as printed, 5 repaired, 2 partial, 4 outstanding |

Exercise 1.1 covers all 26 capitals and 10 digits in one pairwise
classification. The stroke conventions are in `REPRESENTATION.md`.

The exclusion of equal lengths for similar figures fails at scale one and
is corrected (Errata Kinsey-030).
The seven-color preview for a doughnut (`p012_l25`) is proved with
[Chapter 5](Chapter05/MapColors.lean). The sandwich
preview (`p012_l28`) uses the volume interpretation given just before and in
Theorem 10.13. Its median argument needs only boundedness, so it also
handles each ingredient as a finite union of bounded pieces.
The full item and issue lists are in `coverage/`.

Chapter 2 has 62 exercise records for Exercises 2.1–2.34, including the
nine cases each of 2.1 and 2.3, the example requests, and all labeled parts.
Exercise 2.27 uses sequence clusters, not Heine–Borel. Two unqualified
claims have separate counterexamples and repairs. Normalization does not
give a unit vector at zero; that claim is corrected (Errata Kinsey-031). An arbitrary selection of
parallel bisectors need not produce a continuous odd imbalance; that claim
is corrected (Errata Kinsey-013). The
radial homeomorphism and Theorem 2.36 each have independent draft proofs
that avoid the respective obstruction.

Chapter 3 has 46 exercise records covering all 36 numbered exercises,
including both projections, all three product separation cases and each of
the four spaces in both 3.33 and 3.34. Of these records 44 have draft
proofs as stated. Exercises 3.6 and 3.11 have separate refutations and
repairs: use strict rectangle bounds and require the subset itself to be
nonempty, respectively (Errata Kinsey-024 and Kinsey-002). The
integer-indexed reciprocal cover is corrected too (Errata Kinsey-025).
Boundedness of the ambient sequence space and infinite overlap without
excluding empty opens are corrected (Errata Kinsey-032 and Kinsey-033).

Chapter 4 inventories all 21 exercises in 59 records: 57 drafted, 2 open.
The fully drafted headings are 4.1, 4.2, 4.4, 4.5 and 4.7–4.21.
Exercises 4.3 and 4.6 are open. A [connected sum of triangulated
surfaces](Chapter05/SumTriangulation.lean) is triangulated (`exercise_4_11`,
p. 78), also with infinitely many triangles. Supplied proofs for Exercise 4.13 (p. 85)
identify the bipyramid with a sphere (`exercise_4_13_1`) and the two
tetrahedral shells with a disjoint sum of spheres (`exercise_4_13_4`).
The supplied six-vertex triangulation for Exercise 4.10 (p. 76,
`exercise_4_10`) identifies list 3 with the projective plane
(`exercise_4_13_3`), and list 5 is the torus (`exercise_4_13_5`). Across
Chapters 1–4, 164 of 168 exercise records have drafts as stated.

The cutting and pasting of Theorem 4.14 (pp. 79–85) is proved for polygons
(`figure_4_45` to `figure_4_57`), with the connected sums of Figures 4.27
and 4.30, Lemma 4.15 and the conversion after it. This settles the theorem
for every surface with a finite triangulation (`triangulated_standard`).
Radó's theorem that every compact surface has one (`p083_l04`, p. 77), which
the book cites without proof, is [proved here](Chapter04/SurfaceTriangulation.lean):
finitely many closed curves, moved so that they meet in finitely many points,
cut the surface into polygons. Theorem 4.14 therefore
[holds for every nonempty surface](Chapter05/SurfaceClassification.lean)
(`theorem_4_14_corrected`, Errata Kinsey-002).

The discs of a connected sum may be chosen freely. By Theorem 10.16 a closed
disc in a surface has a [plane chart around it](Chapter04/HoleCharts.lean), so
the quotient is a surface [for every choice](Chapter04/ArbitrarySums.lean)
(`exercise_4_7_surface`, p. 72), also when both rims lie in one surface
(`exercise_4_18_surface`, p. 86), and a sum with the sphere
[changes nothing](Chapter04/SphereSums.lean) (`exercise_4_7_arbitrary`).

Joining the rims of two discs in one component adds
[a torus or a Klein bottle](Chapter05/SplitSeams.lean), depending on the
matching; if the discs lie in different components the result is a connected
sum (`exercise_4_18_type`, p. 86). The type of a sum of two closed connected
surfaces [depends only on their types](Chapter05/SumTable.lean) (`sum_type`).
So two pairs of rims between $mT^2$ and $nP^2$ give
[$2m+n+2$ projective planes](Chapter05/DoubleSeams.lean) (`exercise_4_15`,
p. 86). These proofs are in Chapter 5 because they use its invariants.

The four lists with boundary in Exercise 4.21 (p. 89) are
[settled](Chapter05/BoundaryLists.lean) (list 3 [separately](Chapter05/LargeBoundaryList.lean)):
a sphere with one hole, a projective plane with one, a Klein bottle with two
and a projective plane with two. Every boundary circuit is capped by a cone, the
closed list is named by its Euler number and directions, and the open cones
are removed again. Exercise 5.14 (p. 108) reads the same answers from the counts.

An interior point of a side has the square neighborhood of
[Figure 4.40](Chapter04/StarCharts.lean) (p. 76, `figure_4_40`), and the triangles
at a vertex fill the disc of [Figure 4.42](Chapter04/VertexDiscs.lean) (p. 77,
`figure_4_42`). So the combinatorial conditions of Definition 4.11 always give a
surface, also for infinitely many triangles (`triangulated_surface`).

The supplied [interlacing proof](Chapter04/Interlacing.lean) for
Figure 4.55 (`figure_4_55`, pp. 83–84) extracts a second opposing pair
from a binary cut of the cyclic word. It does not assume that the cut
or the subsequent handle moves have already been realized geometrically.

The cells and complexes drawn in §4.1 (pp. 56–58) are built: a
[simplex with all its faces](Chapter05/SimplicialCells.lean) in every dimension
(`figure_4_1`), the [deer, the book](Chapter05/LineDrawings.lean) and the
[globe](Chapter05/GlobePicture.lean) (`figure_4_4`), and
[three complexes on the sphere](Chapter05/ShellPictures.lean) (`figure_4_5`).
A compact surface has diagrams and complexes with
[arbitrarily many polygons](Chapter05/ManyDiagrams.lean) (`p068_l12`, p. 62).

The neighborhoods of [Figures 4.10 and 4.11](Chapter04/PatchPictures.lean)
(pp. 60–61) are assembled from [flat pieces](Chapter04/FlatPieces.lean) with one
common radius: half-discs at an edge point, sectors at a vertex. A connected
triangulated surface with boundary has a polygon diagram with
[all its holes in the middle](Chapter05/HolesInside.lean) (`figure_4_61`, p. 88).
The triangles that touch a piece of the boundary are drawn as a
[plane ring](Chapter05/RimRings.lean) around it (`figure_4_60`, pp. 87–88).

The supplied charts for the sphere zipper (`figure_4_18`, p. 65) and
the torus vertex (`p072_l02`, pp. 65–66) identify the two half-discs
and the four corner sectors by computing every representative.
The supplied [free-side charts](Chapter04/FreeSides.lean) for Figure 4.20
(`figure_4_20_cylinder`, `figure_4_20_band`, pp. 66–67) identify the
intrinsic boundary with two circles on the cylinder and one on the band.
The supplied disc-chart proofs for the Klein bottle (`p073_l16`, p. 67)
and projective plane (`p077_l04`, p. 71) descend charts along the double
covers of Chapter 7. [Neither surface fits into
three-space](Chapter10/Nonembedding.lean) without crossing itself (`p073_l08`,
p. 67; `p077_l07`, p. 71). The chapter includes the compactness argument for a given triangulation,
the finite edge-order criterion, quotient models and the local separation
example. The exact-layer assertion (`p064_l20`) and the finite ordering of
an arbitrary surface (`theorem_4_13`) are corrected (Errata Kinsey-016 and
Kinsey-003).
Subdivision is geometric: polygons are
[cut from their centers](Chapter04/PolygonFans.lean) (`figure_4_35`), the
second barycentric subdivision of any complex of triangles
[triangulates its space](Chapter04/TorusSubdivision.lean) (`p081_l17`), and
one subdivision of a triangulated surface with boundary
[separates its rims](Chapter04/RimSubdivision.lean) (`p093_l17`, p. 87).
With boundary, the unmatched edges of a finite triangulation
[form circles](Chapter05/RimCircles.lean) (`exercise_4_19`, p. 88). Capping
them gives Theorem 4.17 for every triangulated surface
(`theorem_4_17_triangulated`). The boundary of any compact surface also is
[finitely many circles](Chapter05/ClosedCurves.lean) (`rims_exist`), because a
compact connected curve without endpoints is a circle. Filling them gives a
closed surface, so Theorem 4.17 [holds for every nonempty
surface](Chapter05/SurfaceRims.lean) without a given triangulation
(`theorem_4_17_corrected`, Errata Kinsey-002). This proof is in Chapter 5
because it uses the filled surface of Definition 5.16.
The [two-triangle sphere](Chapter05/TwoTriangleSphere.lean) of Figure 4.38
is in Chapter 5 because its identification uses the Euler number.
The empty space is an exception to the literal 4.14 and 4.17 (Errata
Kinsey-002). Non-Hausdorff spaces are excluded on p. 65, so
`theorem_4_17_local` shows why that assumption is needed and is not an
exception. See
`coverage/issues.json` for each unresolved statement.

Chapter 5 inventories all 20 exercises in 46 records: 45 drafted, 1 open.
The complete headings are 5.2–5.20; 5.1 is open. Across Chapters 1–5, 209 of 214 exercise records have
drafts as stated. The supplied [classification](Chapter05/TreeCatalogue.lean)
for Exercise 5.2 (`exercise_5_2`, p. 92) checks the 48 parent lists as
drawings with vertices marked, including completeness and uniqueness.
The topological reading of Table 5.1 (`table_5_1`) is corrected to
isomorphism of graphs (Errata Kinsey-017): two of the six drawings of order six are homeomorphic, and
no other six drawings can avoid a repetition (`table_5_1_bound`).
Figure 5.2(a) shows eight spokes; the count in the prose is corrected
(Errata Kinsey-034).

Filling the holes of a surface gives a surface without boundary, and the cells
of a complex on it with [one new cell for each hole](Chapter05/CappedCells.lean)
form a complex on the result (`p114_l08_topology`, p. 108). The Euler number
therefore grows by the number of holes.

Two complexes of triangles on homeomorphic surfaces, with or without boundary,
reduce to [the same standard diagram](Chapter05/SameDiagram.lean)
(`p110_l26_refinement`, p. 104). This uses that a surface forces conditions (1)
and (2) of Definition 4.16 on [every triangulation](Chapter05/NaturalStars.lean)
and that [capping the boundary](Chapter05/CappedSpaces.lean) gives one closed
surface.

The supplied [common subdivision](Chapter05/TreeMarks.lean) for
`p101_l28` (pp. 95–96) realizes the union of the vertex sets, rather
than just using the union to compute Euler characteristic. The same
edge split gives the two markings of the fork in `table_5_1_counterexample`.

The [homology comparison](Chapter06/EulerComparison.lean) on p. 91
(`p097_l16`) joins Chapter 6's Euler–Poincaré formula and the two square
calculations. It does not assume that arbitrary homeomorphisms preserve
the cellular groups.

[Theorem 5.12](Chapter05/PlatonicSolids.lean) (p. 101) is proved with
existence and uniqueness. The five solids are pasted from their faces and
shown to be spheres (`figure_5_23_geometry`), and every regular polyhedron
that is a sphere is mapped onto one of them, cell by cell. The map comes from
matching [flags](Chapter05/FlagTables.lean): a face, one of its sides and an
end of that side.

The supplied [pyramid family](Chapter05/Pyramids.lean) on p. 103
(`p109_l28`) gives irregular shells of unbounded size with all edge
and link incidences checked in the model of Definition 5.11.
The supplied [projective shell](Chapter05/ProjectiveShell.lean)
(`p109_l29`, also p. 103) uses the six-vertex triangulation of the
projective plane. It is regular of type (3,5) but not a sphere: the
tetrahedron would contradict the lower bound from Exercise 5.15.
This last step uses the later exercise rather than general invariance
of the Euler characteristic.

The graph Euler invariant has a direct homeomorphism argument using local
valence. The surface work instead covers counts for named presentations,
elementary moves, boundary transport, standard parameters and finite mesh
bounds. In Exercise 5.15 (p. 109), a supplied radial projection realizes
the tetrahedral triangulation (`exercise_5_15_3_sphere`), and incidence
alone gives its sharp counts of four vertices, six edges and four faces
(`exercise_5_15_2_sphere`). A supplied proof for the projective plane
uses Chapter 7's antipodal covering to bound the Euler number by one
(`exercise_5_15_2_projective`). The third mesh attains the resulting
minima $(6,15,10)$ (`exercise_5_15_3_projective`). For the torus the two
circle coordinates have no square roots, even in combination, which bounds the Euler
number by zero (`exercise_5_15_2_torus`). The cyclic mesh attains
$(7,21,14)$ (`exercise_5_15_3_torus`). The sixteen faces of Exercise 5.16
are identified with the Klein bottle in the same way, and flipping one side gives a
[second eight-vertex triangulation](Chapter05/KleinTriangulations.lean) that no
renaming matches with the first (`p115_l11`). This does **not** establish
the homeomorphism types of all the meshes.

The standard closed surfaces are [pairwise different](Chapter05/Distinct.lean)
(`p096_l07`, p. 90): functions without square roots count the handles or
crosscaps, and a further obstruction separates the two families.

[Theorems 5.10 and 5.13](Chapter05/EulerInvariance.lean) are proved for
arbitrary finite two-complexes, and 5.13 also for surfaces with boundary.
The book cuts into triangles and then follows the moves. Here the Euler number
is two less the rank of the circle-valued maps off one interior point, counted
up to maps with a continuous angle; this rank does not mention the complex.
For finite triangulations of closed connected surfaces the Euler number together
with orientability [classifies](Chapter05/EulerInvariant.lean) them
(`theorem_5_14_triangulated`). The book calls a surface nonorientable when it
contains a twisted band. On a closed surface this happens
[exactly when](Chapter05/BandOrientation.lean) the triangles cannot be directed
consistently (`p143_l04`, p. 137): a band in a connected sum can be
[moved off](Chapter05/BandSplit.lean) the seam, so one of the summands already
contains a band. This proves Theorem 5.14 for all nonempty surfaces and for
counts from any finite complex (`theorem_5_14_corrected`, Errata Kinsey-002),
together with the shortcuts after it (`p113_l14`).

On a connected surface any finite family of separate closed discs can be
[moved to any other](Chapter05/DiscFamilies.lean) of the same size, so a
surface with discs removed depends only on their number. This proves
Theorem 5.17 [for all nonempty surfaces](Chapter05/SurfaceRims.lean)
(`theorem_5_17_corrected`, p. 108, Errata Kinsey-002), and the list in
Exercise 5.17 (`exercise_5_17`, p. 109) is complete: torus, cylinder, Möbius
band and Klein bottle, besides the empty surface.

The characteristic of a connected sum is [two less than the sum of the
two](Chapter05/SumEuler.lean) (`exercise_5_11_1`, p. 107). The surfaces may be
disconnected: a complex is cut along the components of the two discs.

Exercise 5.10 (p. 107) is [settled](Chapter05/Reclassified.lean) for the three
triangle lists and the three remaining polygons. Each proof computes the
Euler number and a consistent direction or a twisted pair, shows that only
one normal form has these values, and names the surface by Chapter 4.

For coloring, the average-side estimate (`lemma_5_21`) is corrected by
asking for three edge ends at every vertex (Errata Kinsey-005). Lemma 5.20 needs
the same condition and a [connected surface](Chapter05/AverageSides.lean)
(`lemma_5_20_corrected`, Errata Kinsey-056). There are
also an induced-subgraph argument, the Heawood bound
for incidence data of characteristic at most one, and a sharp seven-color
incidence example at zero. A supplied construction for Exercise 5.19
(p. 113, `exercise_5_19`) gives six path-connected countries on the
projective plane with an arc of shared border for every pair. The same
dual map works for any triangulation and gives the Klein map of Exercise
5.18 (p. 112, `exercise_5_18`) and seven mutually adjacent countries on the torus
(`seven_countries`).

A [map](Chapter05/PolygonCountries.lean) on a surface is a pile of polygons
pasted onto it, as on pp. 109–110. Its Euler number depends
[only on the surface](Chapter05/PileSurfaces.lean), which gives seven colors for
the torus and the Klein bottle and six for the projective plane and the
Möbius band. [Explicit maps](Chapter05/SharpMaps.lean) show that seven, six and
six are needed on the torus, the projective plane and the band
(`theorem_5_22`, `theorem_5_23`, `exercise_5_20`). Plane and sphere need
[equally many colors](Chapter05/PlaneMaps.lean) (`p116_l14_projection`), and
[five are enough](Chapter05/FiveColors.lean) (`p116_l06`). Theorem 5.25 is
proved for all surfaces except the sphere (`heawood_maps`), where it is the
four-color theorem. On the Klein bottle [six colors are
enough](Chapter05/KleinSix.lean) and needed (`p121_l12`, p. 115), one fewer than
the Heawood number, so Conjecture 5.26 fails there
(`conjecture_5_26_counterexample`), as the book says itself. The four-color theorem
and maps attaining the bound on surfaces of negative characteristic remain open.

Chapter 6 has 43 exercise records across 18 headings. Of these, 40 are
drafted as stated, including all nine parts of Exercise 6.10. Exercise
6.6 points to an exercise without a complex; its three parts are
corrected to use Figure 6.9 (Errata Kinsey-023). All seven classifications in
6.16 are drafted; six of them compute the second Betti number from the
faces or the word. Cumulatively 249 of 257 exercise records
have drafts as stated.

On p. 130 the [cycle decomposition](Chapter06/Comparisons.lean)
(`p136_l08_corrected`) shows that the 1-cycles are exactly the sums of loops,
where the text asks for one loop (Errata Kinsey-035). Torsion needs a
2-chain, not one cell (Errata Kinsey-036).

On p. 117 the [loop obstruction and correction](Chapter06/EdgeEnds.lean)
for `p123_l25` distinguish the closed edge from its parameter interval.
The signed boundary reverses even for a loop, where both boundaries
are zero. The original statement is corrected (Errata Kinsey-018).

The supplied [ball boundary proof](Chapter10/HalfBall.lean) on p. 134
(`p140_l02_manifold`) extends the three-ball charts to every positive
dimension. Theorem 10.1 excludes a full chart at a centered half-ball
point, independently of the ambient frontier calculation.

The drafts cover signed incidence, ordered simplex cancellation, integral
quotients, explicit torsion, component and wedge calculations, the
three-sheet chart obstruction and Euler–Poincaré. The supplied
[Figure 6.29 calculation](Chapter06/ShellTrees.lean) (`figure_6_29`)
derives the root paths from the actual edge incidences, including all
32 edges of the branching tree. The comparison on p. 140
(`p146_l18`) now has a separate wedge-point obstruction: a punctured
chart cannot meet both summands without disconnecting. The collapsed-rim
sphere has a separate quotient argument. The general cellular
boundary theorem still needs a bridge beyond the polygonal, ordered
and subdivision cases. Theorem 6.20 is
[proved](Chapter06/SurfaceTopGroup.lean) for every nonempty compact connected
surface without boundary (`theorem_6_20_corrected`, Errata Kinsey-002).
Topological
invariance, geometric component and cavity claims, and the remaining
classification steps are not inferred from the calculations. Triangulated
closed connected surfaces with isomorphic groups are
[homeomorphic](Chapter06/SurfaceGroups.lean) (`homology_names_surface`); the
remark on p. 140 about any complex (`p146_l20`) stays open.

Chapter 7 inventories 39 exercise records across 15 headings. All have
drafts as stated except 7.11(3). In 7.11 the sphere covers only
[itself and the projective plane](Chapter07/SphereCovers.lean), and the
compact connected covers of the two-handled torus are exactly the
[tori with at least two handles](Chapter07/GenusTwoCovers.lean). Its
noncompact covers are not described, so 7.11(3) stays open. The
drawings of Example 7.20 and Exercises 7.13 and 7.14 are realized by
[cutting both handles](Chapter07/HandleCuts.lean); their total spaces have
five, three and six handles. Cumulatively 287 of 296 exercise records have
drafts as stated.

The drafts construct integral chain and quotient maps, including the
degenerate simplex case, and compute the maps for the specified cell
presentations. A sign on an image cell does not in general record its
degree (`p163_l04`, Errata Kinsey-020), and vertex values fix only the
image simplices of a simplicial map (`p157_l17`, Errata Kinsey-019). Also
corrected are the need for surjectivity in a connected-image argument, the
caption of Figure 7.7, the empty covering space, and the difference between
one vertex and one cycle (Errata Kinsey-037 to Kinsey-040).
The covering arguments include fiber constancy, manifold charts, explicit
projections and a lifted finite complex when its closed base cells fit in
evenly covered patches. The supplied [refinement proof](Chapter07/SmallCells.lean)
for Theorem 7.19 (`p173_l13`, p. 167) uses the later shrinking-star theorem
and one more subdivision to fit closed simplices in basic neighborhoods.
[Theorem 7.19](Chapter07/CoverEuler.lean) itself does not use that
refinement: it lifts the open cells of any complex and compares the counts
through the invariance of the Euler number. Triangulations of closed
surfaces [lift](Chapter07/LiftedMesh.lean) to finite covers, and every
triangulated closed surface whose triangles cannot be directed has an
[orientable two-fold cover](Chapter07/OrientationCover.lean) with one handle
fewer than the surface has crosscaps. The printed claim (`p173_l09`, p. 167) is
proved for [every surface](Chapter07/OrientedSurfaces.lean), compact or not,
with boundary or without.
The supplied proof that sphere loops
contract (`p172_l22_homotopy`, p. 166) uses the Chapter 9 chart argument,
not vanishing first homology.

Chapter 8 inventories 26 exercise records under 13 headings; 23 have
drafts as stated. Exercises 8.1, 8.2, 8.4–8.6 and 8.9–8.13 have drafts
throughout. Exercise 8.3 still needs the geometric reduction to the
standard diagram. The equilateral mesh in 8.7 and the directed prism in
8.8(2) are corrected (Errata Kinsey-021 and Kinsey-022); 8.8(1) uses the
rectangle orientation. Cumulatively 310 of 322 exercise records have
drafts as stated.

The finite simplicial work constructs barycentric subdivisions on the
same realization, obtains the star condition for a continuous map after
subdividing the source, and compares induced maps across arbitrary depths.
It includes homotopy invariance on cycles, composition and the induced
isomorphism for a homeomorphism. The algebraic elementary moves do not
establish the unrestricted cellular statements of 8.2–8.5. Geometric
subdivision and common-refinement issues and the historical claims in 8.6
remain open. The supplied [staircase construction](Chapter08/Staircase.lean)
(`p185_l18`, pp. 179–180) realizes the cylinder by cutting the ordered
weights at the specified height. The ledger also
distinguishes the printed degree shift, orientation and noncycle claims
from their qualified versions.

Chapter 9 inventories 21 exercise records under 13 headings. Of these,
all have drafts as stated, including both junction checks and the full
associating homotopy in 9.8. Exercise 9.2 [classifies](Chapter09/GlyphTypes.lean)
all 36 letters and digits up to homotopy type.
For 9.6 a homeomorphism first moves the missing point to the middle of the
polygon; the [punctured polygon](Chapter09/PuncturedPolygons.lean) then
contracts to a bouquet of circles, one for each pair of sides.
Cumulatively 331 of 343 exercise records have drafts as stated.

The drafts cover homotopy invariance in both the finite simplicial and
singular models, retractions, based loop arithmetic, a noncommuting example
and the triviality of the three-sphere group. Alongside the overlapping
time slices, the supplied [end restriction](Chapter09/Ends.lean) and
[chain argument](Chapter09/EndChains.lean) for Theorem 9.2 (`p192_l11`,
`p192_l24`, p. 186) use the actual product approximation at any depth.
Connectedness alone is insufficient for 9.15 and 9.17 (Errata Kinsey-001).
Both are proved for path-connected spaces: for 9.17 the
[degree-one Hurewicz isomorphism](Chapter09/Hurewicz.lean) sends a loop to
its homology class, and so the fundamental group determines first homology
(`p203_l34_h1_corrected`, p. 197). The sphere recognition results in higher
dimensions remain open. The fundamental
group and the homology groups are [equally good](Chapter09/SurfaceLoops.lean)
at telling the standard surfaces apart (`p203_l22`, p. 197). A nonempty
compact connected surface whose first homology group is zero is
[a sphere](Chapter09/TrivialFirstGroup.lean) (`p204_l08_corrected`, p. 198,
Errata Kinsey-002).

Chapter 10 inventories 16 exercise records under nine headings. All 16
have drafts, including three observations in 10.6, the three counts in
10.8 and all four seam systems in 10.9. The last identification in each
printed system acts on the lower face alone, leaving an exposed upper
face. None is a boundaryless three-manifold, so no conditional orientation
classification is required. Cumulatively 347 of 359 exercise records have
drafts as stated.

The drafts derive Brouwer's theorem by subdivision, the antipodal
obstruction by logarithm lifting and simultaneous bisection by continuous
selection of median planes. They also cover convex planar separation,
half-ball charts, the three-torus, the twisted cube in 10.7 and the
incidence-count part of the Euler argument. Open items include gaps in
the cellular proof, ambient extension in higher dimensions, the
horned sphere, general geometric links and the manifold recognition claims.
The full [Jordan curve theorem](Chapter10/Jordan.lean) is proved for every
embedded circle in the plane (`theorem_10_14`, p. 208), by lifting
logarithms. For a [simple closed polygon](Chapter10/PolygonSides.lean) the
parity of ray crossings does not depend on the ray (`p215_l10_plane`,
p. 209) and tells the two components apart (`theorem_10_14_polygon`). That the curve is
the boundary of [each side](Chapter10/JordanBoundary.lean) is proved as an
addition; the book does not state it. The
[extension of a Jordan curve](Chapter10/Schoenflies.lean) to a homeomorphism
of the plane (`theorem_10_16`, p. 211) is proved by cutting the inside into
ever smaller pieces in step with the round disc. The
[snowflake curve](Chapter10/Snowflake.lean) is an embedded circle
(`p216_l14`, p. 210). The [detours](Chapter10/Detours.lean) drawn in
Figures 10.10 and 10.11 (`figure_10_10`, `figure_10_11`, pp. 209–210) run
along [polygons parallel](Chapter10/ParallelPolygons.lean) to the given one.
In the untwisted cube, the supplied displacement charts identify the
interior and face balls (`figure_10_17`, p. 214), the four edge lunes
(`figure_10_18`, pp. 214–215) and the eight vertex triangles (`p222_l04`,
pp. 215–216), including the identifications on their common sides.
In the cube of Example 10.19 the four corner pieces at the vertex have a
[projective plane as frontier](Chapter10/FlippedCube.lean), so the vertex has no
ball neighborhood, and [eight small cubes](Chapter10/FlippedCells.lean) make the
space a pseudomanifold that is not a manifold (`figure_10_21`, pp. 216–217).
The projection in Figure 10.6 (`p210_l02`, p. 204) now has all six cell
images. Supplied proofs identify the complementary intervals on the
transverse line (`p214_l23`, pp. 208–209) and contract loops in the round
exterior (Figure 10.14, `figure_10_14`, pp. 211–212).
The [separation theorem](Chapter10/JordanBrouwer.lean) for a sphere in n-space
(Theorem 10.15, p. 210) is proved for n at least two (`theorem_10_15_corrected`,
Errata Kinsey-006), from singular chains in the
[complement of a sphere](Chapter10/SphereComplements.lean).
The degree-zero groups, the ray from a boundary point and the loop that turns
back are corrected (Errata Kinsey-043 to Kinsey-045).

Chapter 11 covers all 25 exercise headings. Of 84 records of kind
`exercise`, 82 have drafts and 2 are corrected (429 of 443 drafted
cumulatively). Applying d twice in 11.25(1) and (2) is corrected for C²
coefficients, as is 11.23(1) (Errata Kinsey-007). The sketch
exercises use formulas, directed trajectories and contour data rather than
drawings. Exercise 11.12 is proved: the [angle across one
sector](Chapter11/SectorIndex.lean) and then [Theorem 11.9](Chapter11/CurvedIndex.lean)
(`theorem_11_9`, p. 229), also with curved boundary lines. The [model critical
points](Chapter11/PhaseFigures.lean) of Figures 11.11 and 11.12 are divided into
such sectors (`figure_11_12`, p. 229). The six readings in 11.13 put the sector
counts of the drawings into the formula.

The supplied [torus portraits](Chapter11/TorusPortraits.lean) for
Exercise 11.23 on p. 240 (`exercise_11_23_1`, `exercise_11_23_2`) use
modified coefficients with exact angular models. The earlier zero sets
and first integral alone do not determine those portraits.

The three surfaces of [Figure 11.17](Chapter11/Corners.lean) (`figure_11_17`,
p. 233) are homeomorphic, and no two are diffeomorphic: a diffeomorphism
keeps the number of corners, which is 0, 4 and 8.

The degree of a sphere map is also read on
[simplicial homology](Chapter11/SphereDegrees.lean), as in the proof of
Theorem 11.4 (pp. 225–226), and does not depend on the triangulation. This
gives the reflection sign (`theorem_11_4`), the antipodal degree of
Exercise 11.9 (`exercise_11_9`) and Theorem 11.15 (`theorem_11_15`,
pp. 235–236). The planar winding number is this degree
([`p230_l31`](Chapter11/TurnDegree.lean), p. 224), and the simplex of
Figure 11.8 has its [radial triangulation](Chapter11/SwappedSimplex.lean)
(`figure_11_8`). The same statements for singular homology are not proved.

The [Poincaré index theorem](Chapter11/IndexTheorem.lean) for the disc
(`theorem_11_10`, p. 230) is proved for discs of any shape in every dimension
from two on, and the index does not depend on the disc (`p234_l12`, p. 228).
The proof moves the zeros apart and counts them with signs; it does not use
the cuts of the printed proof. Those are built separately: disjoint discs
with [edges](Chapter11/CutFigures.lean) to the boundary (`p237_l03`,
`figure_11_14`, p. 231) and with solid tubes (`figure_11_15_corrected`, Errata
Kinsey-058). A tube or an edge without zeros
[does not change the winding](Chapter11/IndexDiscs.lean) (`p237_l18`).

The [island results](Chapter11/IslandCount.lean) on p. 232 are proved for
coasts of any shape: the flow winds once (`exercise_11_15`), peaks and pits
have index one and passes minus one (`p238_l07`), and the count is one, also
with lakes (`p238_l12`, `exercise_11_17`).

The [index theorem for surfaces](Chapter11/IndexSum.lean) (`theorem_11_17`,
p. 236) is proved for every compact smooth surface. The index does not depend
on the chart (`p241_l07`, p. 235), two fields with isolated zeros have the same
index sum, and one field with the right sum comes from a triangulation. That
field also has the local forms of [Figure 11.26](Chapter11/ModelFields.lean)
(`figure_11_26`, p. 240). Exercises 11.21 and 11.22 follow for
[sums of tori and of projective planes](Chapter11/HandledIndex.lean). The
[sphere](Chapter11/SphereIndex.lean) with a small cap removed (`figure_11_22`)
and the [lift to the sphere](Chapter11/LiftedFields.lean) of a field on the
projective plane (`p243_l15`, p. 237) are proved too. The proof does not
use the book's [surgery on handles](Chapter11/HandleSurgery.lean); that is proved
separately for the torus (`figure_11_23`, `figure_11_24`, p. 238) and the Klein bottle
(`figure_11_25`, p. 239), with [smooth models](Chapter11/RolledModels.lean) of both.

The classical integral theorems of §11.4 (pp. 244–245) are proved.
[Green's theorem](Chapter11/GreenRegions.lean) (`theorem_11_27_corrected`, Errata
Kinsey-008) holds for a region between one outer and finitely many inner
piecewise smooth simple closed curves, and `p250_l25` states it for
[one-forms](Chapter11/PlaneForms.lean). The
[circulation theorem](Chapter11/SurfaceStokes.lean) (`p251_l02_stokes`) holds for
compact oriented surfaces with boundary, and the
[divergence theorem](Chapter11/SolidFlux.lean) (`p251_l02_divergence`) for compact
solids with smooth boundary.

The drafts distinguish continuous fields from locally unique C¹
flows (`p228_l26`, Errata Kinsey-027), planar turns from degree in a homology coordinate, and smooth
cubical Stokes from integration on arbitrary cells. The remaining gap
is Stokes' theorem on the cellular chains of earlier chapters. Corrections include the portrait sign, contours with several flow
lines, the smoothness of an island height, the circle parameter, the order of
integration (Errata Kinsey-028 and Kinsey-046 to Kinsey-049), regularity
for successive differentials and the displayed Green formula.

The Appendix (printed 247–255) includes all 13 exercise headings in 25
draft records. These separate the three sums in A.3, both conclusions
each of A.6, A.8 and A.9, both reductions in A.11, five homomorphism
families in A.12 and the matrix and two products in A.13. Both A.11
groups have rank one; only the second has torsion. A.12(5) classifies
all integer endomorphisms, which shows that the remark at `p167_l02` is
informal: the homomorphism group is finitely generated, not finite.

The Appendix has no open items. In `p256_l31` the two formulations of
independence in A.5(2) disagree (Errata Kinsey-026). The order-two counterexample and
the nonzero-coefficient correction have separate drafts. The basis
arguments use the displayed coefficient criterion. Rank-nullity uses
the domain of rank in A.6, with no commutativity assumed of the target.

## Final reconciliation

The inventory reaches the end of the mathematical text at PDF 261.
PDF 262–270 are references and index, not another unit. There are
1,967 distinct item IDs, 61 matching open issues, 64 corrected items and
84 exclusions with reasons. Exclusions are outside the item totals. Open
items still include literal claims with counterexamples, because their
verdict or their corrected proof is outstanding. A correction is not
counted as a proof of the original.

Of 468 records of kind `exercise`, 454 have drafts, 9 are corrected
and 5 are open.
At heading level, 207 are fully drafted as stated. Five more have
separate repairs (3.6, 3.11, 6.6, 8.7 and 11.25), 2 are partial and
4 remain outstanding. The partial count includes the repaired second part of 8.8; 11.25 is counted
only under repairs. This is why status counts on exercise records
alone do not reproduce the heading breakdown.

The largest gaps are in Chapters 4–5 (24 open items): the
cavities and handles of Table 4.1, and map coloring.
Later gaps include general cellular invariance and refinements, spine
identifications, sphere recognition in higher dimensions,
ambient extension in higher dimensions, and Stokes on arbitrary cells.
The remaining work is issue resolution, not more pages.
