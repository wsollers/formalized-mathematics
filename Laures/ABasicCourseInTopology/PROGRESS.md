# Formalization progress

Gerd Laures and Markus Szymik, *A Basic Course in Topology* (2025).
The source pass was written without running Lean. `Laures` is now part of the
[default build](../../BUILD.md), and CI compiles every module. Implemented means
a declaration with a definition or a complete proof; referenced means a reused
notion. `corrected` counts printed statements that are wrong, have an entry in
[errata.tex](errata.tex) and have a proved corrected version. They are neither
implemented nor open. Counts refer to source items.
[OBJECTION.md](OBJECTION.md) has the reasoning for each doubtful passage,
including two that we had misread.

| Scope | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| 1.1 | 58 | 3 | 1 | 0 | 62 |
| 1.2 | 34 | 4 | 1 | 0 | 39 |
| 1.3 | 32 | 3 | 0 | 0 | 35 |
| 1.4 | 26 | 14 | 0 | 0 | 40 |
| Chapter01, PDF 12–28, printed 1–17 | 150 | 24 | 2 | 0 | 176 |
| 2.1 | 25 | 2 | 0 | 1 | 28 |
| 2.2 | 28 | 0 | 0 | 0 | 28 |
| 2.3 | 14 | 0 | 0 | 0 | 14 |
| 2.4 | 60 | 5 | 0 | 5 | 70 |
| Chapter02, PDF 29–49, printed 19–39 | 127 | 7 | 0 | 6 | 140 |
| 3.1 | 44 | 2 | 5 | 0 | 51 |
| 3.2 | 75 | 3 | 5 | 2 | 85 |
| Chapter03, PDF 50–62, printed 41–53 | 119 | 5 | 10 | 2 | 136 |
| 4.1 | 72 | 3 | 4 | 0 | 79 |
| 4.2 | 27 | 0 | 0 | 0 | 27 |
| 4.3 | 29 | 0 | 0 | 0 | 29 |
| 4.4 | 32 | 2 | 0 | 0 | 34 |
| 4.5 | 52 | 2 | 3 | 0 | 57 |
| Chapter04, PDF 63–92, printed 55–84 | 212 | 7 | 7 | 0 | 226 |
| 5.1 | 47 | 7 | 0 | 1 | 55 |
| 5.2 | 74 | 4 | 3 | 0 | 81 |
| 5.3 | 42 | 1 | 0 | 0 | 43 |
| Chapter05, PDF 93–108, printed 85–100 | 163 | 12 | 3 | 1 | 179 |
| 6.1 | 26 | 4 | 0 | 0 | 30 |
| 6.2 | 48 | 5 | 1 | 0 | 54 |
| 6.3 | 52 | 8 | 2 | 0 | 62 |
| 6.4 | 58 | 1 | 1 | 0 | 60 |
| Chapter06, PDF 109–133, printed 101–125 | 184 | 18 | 4 | 0 | 206 |
| 7.1 | 63 | 13 | 0 | 0 | 76 |
| 7.2 | 61 | 6 | 0 | 0 | 67 |
| 7.3 | 83 | 2 | 2 | 8 | 95 |
| Chapter07, PDF 134–161, printed 127–154 | 207 | 21 | 2 | 8 | 238 |
| 8.1 | 69 | 5 | 4 | 0 | 78 |
| 8.2 | 13 | 1 | 0 | 0 | 14 |
| 8.3 | 22 | 5 | 0 | 0 | 27 |
| 8.4 | 26 | 1 | 0 | 0 | 27 |
| 8.5 | 80 | 1 | 2 | 0 | 83 |
| Chapter08, PDF 162–189, printed 155–182 | 210 | 13 | 6 | 0 | 229 |
| 9.1 | 48 | 2 | 1 | 0 | 51 |
| 9.2 | 29 | 1 | 0 | 0 | 30 |
| 9.3 | 17 | 7 | 1 | 0 | 25 |
| 9.4 | 35 | 3 | 2 | 0 | 40 |
| 9.5 | 40 | 0 | 1 | 12 | 53 |
| Chapter09, PDF 190–212, printed 183–205 | 169 | 13 | 5 | 12 | 199 |
| 10.1 | 26 | 8 | 2 | 0 | 36 |
| 10.2 | 32 | 6 | 4 | 0 | 42 |
| 10.3 | 24 | 5 | 2 | 0 | 31 |
| Chapter10, PDF 213–223, printed 207–217 | 82 | 19 | 8 | 0 | 109 |
| 11.1 | 21 | 19 | 0 | 1 | 41 |
| 11.2 | 67 | 16 | 4 | 2 | 89 |
| 11.3 (Outlook) | 45 | 15 | 3 | 2 | 65 |
| Chapter11, PDF 224–242, printed 219–237 | 133 | 50 | 7 | 5 | 195 |
| Book total | 1756 | 189 | 54 | 34 | 2033 |

Chapter01 includes the four sections, supplements, figure claims and Exercises
1–23, including all lettered and primed parts. Of 54 records classified as
exercises, 52 are proved and two are corrected:

- Exercise 4 (Laures-001): the circle restriction is twice the unit discrete
  distance. It induces the discrete topology. Both requested local bases are
  included.
- Exercise 12 (Laures-002): the proposed unions miss the full singleton space.
  The corrected construction uses the usual ray subbasis.

Chapter02 covers the universal properties of induced and coinduced
topologies, products, pullbacks, sums, identifications and pushouts, with
the cell and surgery supplements. Exercises 24–48 have 37 exercise records:
36 proved and one open (29, the planar alphabet classification). The five
other gaps concern surgery dimension, bounding manifolds, three- and
four-dimensional presentations, and the smooth exotic-sphere claim.
Exercise 45's topological result is separate from that smooth claim.
The supplied embeddings for `figure_2_2` and `figure_2_3` in
`Chapter02/Knots.lean` have exhaustive overpass tables. These
realize the diagrams; they do not classify the complements in Chapter03.
The supplied [torus surgery](Chapter02/TorusSurgery.lean) for Figure 2.10
(printed 37) cuts the two polar caps of the sphere at height four fifths, glues
in a tube and gives an explicit homeomorphism with the torus.

Chapter03 covers connectedness, components, local connectedness, separation
and extension, including the dyadic and series constructions, complements
and the regularity supplement. Exercises 49–63 have 23 exercise records:
21 proved and two corrected (52 and 53). Ten statements are corrected:

- Five empty cases in 3.1 (Laures-003): the connectedness tests, intervals,
  unions, and Exercises 52 and 53.
- Three qualifications for decompositions and metric separators: the two
  steps that split a function need separators or a continuous source
  (Laures-004), and the real distance quotient needs nonempty sets
  (Laures-005).
- Two claims made with the unrestricted definition of complete regularity
  (Laures-006). The nonnormal example and the cube criterion use the usual
  convention.

Two assertions about knot complements are open. The general failure of
complement invariance is addressed independently by a planar example.

Chapter04 covers compactness, proper maps, products and filters, mapping
spaces, locally-compactly generated spaces and weak Hausdorff reflection.
Exercises 64–81 have 29 exercise records: 26 proved and three corrected. No
record is open. Seven statements or proof steps are corrected:

- A supremal clearance need not give a Lebesgue radius at equality
  (Laures-007).
- The converse in Exercise 70 and the two conclusions of Exercise 75 need
  a nonempty product (Laures-008). A single empty factor hides arbitrary bad
  factors.
- The reciprocal probe's printed argument, the first factor's claimed local
  compactness, and the two-point argument read with disjoint neighborhoods
  need the qualifications in Laures-010 to Laures-012.

The extension statement for the evaluation closure is correct as printed,
because the book's compact spaces are Hausdorff (Laures-009, a misreading of
ours).

Chapter05 covers continuous actions, coset and orbit spaces, orthonormal
frames, Grassmannians, fixed loci, Weyl groups and proper actions. Exercises
82–98 have 29 exercise records, all proved, including the
flag stabilizers, the two origin charts and descent of properness.
The supplied [inversion proof](Chapter05/SmoothInversion.lean) for
Remark 5.1.3 (`p094_l35`) applies the implicit function theorem at the
identity without assuming continuity of inversion. The supplied
[symmetric product proof](Chapter05/SymmetricCircle.lean) on p. 95
(`p103_l25_higher`) splits off the circle using doubled phases, then
compares fundamental groups in degrees at least two. Two more supplied
proofs finish that page. [Products of linear forms](Chapter05/SymmetricProjective.lean)
identify the nth symmetric product of the complex projective line with complex
projective n-space (`p103_l17`, with n factors as in Laures-014). The
[gaps between ordered points](Chapter05/SymmetricFibers.lean) on the circle give
the simplex fibers in the real case (`p103_l26`).

Three statements are corrected: the dimension of the projective space that
classifies lines (Laures-013), the index in the symmetric-product formula
(Laures-014) and the real non-homeomorphism claim, which fails in degree one
(Laures-015). One record is open:

- Existence of faithful finite-dimensional representations of compact Lie groups.

Chapter06 covers paths and loops, Moore composition, the path-component
functor, open-cover gluing, homotopy classes, circle lifting and degree,
the disk fixed point theorem, the mapping-space splitting, winding and
rotation. Exercises 99–110 have 24 exercise records: 23 proved and one
corrected. All five numbered parts of 100 are included, with products,
pullbacks, sums and pushouts treated separately.

Theorem 6.2.2, the convex-set assertion and Exercise 102 need nonempty spaces,
sets or domains respectively (Laures-003, Laures-016 and Laures-017). A
compact-open image equality in the proof of 6.4.11 fails for a one-point test
set (Laures-018); the homeomorphism is proved by continuous path lifting
instead. No record is open. The note to Exercise 105 (p. 117) is proved for the
trefoil: the [covering by ordered roots](Chapter09/Trefoil.lean)
(`p125_l10_knot`) maps the fundamental group of its complement onto the
symmetric group on three letters, and no sphere has a noncommutative fundamental
group. The [suspension proof](Chapter09/StableComplements.lean)
(`p125_l11_stable`) covers every embedded circle and uses Theorem 3.2.6.

Chapter07 covers path groupoids, basepoint transport, higher loops, the
three van Kampen statements, free products, cell attachments, and selected
space and presentation computations. Exercises 111–126 have 31
exercise records, all proved.

The supplied [infinite-stage proof](Chapter07/InfiniteProjective.lean)
for Exercise 123 (`exercise_7_3_123_infinite`, p. 153) uses compactness
of both the interval and the homotopy square. Each map factors continuously
through a finite projective stage.

The supplied [interval collapse](Chapter07/CollapseLink.lean) in §7.3
(`p155_l16`) gives a homotopy inverse and both homotopies for the torus
axes. This is separate from the earlier open-cover group calculation.

The [orientation calculation](Chapter07/AngleOrientation.lean) on p. 152
(`p159_l14`) compares centered angle charts with the alternating pairing
of the two winding coordinates. The latter sign test applies without
differentiability or a contraction of the based kernel.

The supplied [group calculation](Chapter07/KleinPresentation.lean) for
Exercise 124 (`exercise_7_3_124_group`, p. 153) identifies the actual
[square](Chapter07/KleinSquare.lean) with the glide quotient, then uses
the later [plane cover](Chapter08/KleinMotions.lean) to read off the two
exponents of a reduced word from the endpoint over the origin. The
[homeomorphism](Chapter07/KleinCrosscaps.lean) with two crosscaps
(`exercise_7_3_124_homeo`) cuts the glide quotient into two Möbius bands and
matches each with a projective plane minus a disk. It holds for one explicit
pair of disks; other choices would need independence of the disks (p. 150).

For Exercise 126 (`exercise_7_3_126_group`, p. 154) the two solid tori are
enlarged by [open collars](Chapter07/Collars.lean), so van Kampen applies, and
the matrix gives the relation: the group is ℤ modulo the first entry.

The supplied [cell attachment](Chapter07/TorusAttachment.lean) in §7.3
(`p155_l20_attachment`, p. 148) presses the disk onto the square and glues it to
the two axes. The result is the torus, and in the free generators given by the
two axis loops the attaching loop is the commutator.

The supplied [realization functor](Chapter07/FunctorialRealization.lean) in §7.2
(`p153_l29`, p. 146) sends each group to a based space with that fundamental
group, naturally in the group. The space is the quotient of a contractible
space of group-valued labelings by left translation.

The supplied [graph proof](Chapter07/GraphLoops.lean) in §7.3 (`p154_l34`,
p. 147) shows that the fundamental group of any graph realization is free at
every point. It computes the whole path groupoid, which the edges generate
freely.

The supplied [surface groups](Chapter07/SurfaceGroups.lean) in §7.3
(pp. 149–151) compute the fundamental group of every iterated connected sum of
tori (`p157_l10`) or projective planes (`p157_l34`), for any choice of embedded
disks. The rim of any disk in a torus reads the commutator (`p156_l35`). So
genus and crosscap number are homotopy invariants and the two families are
disjoint. Exercise 125 is proved by [amalgamation](Chapter07/NeckGroups.lean)
of two punctured tori along the neck (`exercise_7_3_125_double`, p. 153).

The supplied [puncture proof](Chapter07/PlanePunctures.lean) in §7.3
(`p154_l33_plane`, p. 147) compares a plane with n punctures to every chain of n
linked circles, for any marks. It splits off one puncture at a time.

The supplied [gluing proof](Chapter09/LensGluing.lean) (`p161_l08_lens`, p. 154)
matches the spaces of Exercise 126 with lens spaces when the entry `a` is
nonzero. The unrestricted claim is corrected (Laures-028): for `a = 0` the
fundamental group is infinite.

The eight open records are the spines and polygons drawn for the pretzel and
two-crosscap surfaces, independence of the chosen disks, surface classification,
the based torus kernel and mapping classes, and general three-manifold
splittings. The claim that translation is a homomorphism is corrected (Laures-019): it is a homeomorphism.

Chapter08 covers local charts and operations, lifting, monodromy, realization
of transport systems, regular and universal covers, and the pointed and
Galois correspondences. Exercises 127–148 have 32 exercise records, all
proved. The [pretzel count](Chapter08/PretzelCovers.lean) for Exercise 147
(`exercise_8_5_147`, p. 182) gives fifteen isomorphism classes of path connected
double coverings: they match the subgroups of index two in the surface group.

The supplied [self-cover constructions](Chapter08/KleinTriples.lean)
for Figure 8.7 (`figure_8_7`, p. 167) stretch one plane coordinate at a
time and track the endpoints of both generators. The [action comparison](Chapter08/KleinActions.lean)
realizes the reverse cycle as a deck transformation in Example 8.5.9
(`example_8_5_9_triple`, p. 177) and rules out any further path-connected
three-sheeted covers in Exercise 145 (`exercise_8_5_145_exhaustive`, p. 182).

In the Riemann surface supplement (printed p. 161), the supplied proof
of `p168_l15` restricts a local analytic inverse to the coordinate axis.
The analogous argument works for either nonzero partial derivative.
The necessity claim `p168_l14` is corrected (Laures-022): even a line
can be given by an equation with both partials zero everywhere on it.
The branched-cover claim `p168_l16` is corrected to remove the finitely many
bad values (Laures-023). Its example, the graph of a function, is
`p168_l16_graph`.

Three further statements are corrected: inversion has one sheet
(`p163_l32_signed`, Laures-020), the identity's whole-circle chart
does not trivialize squaring (`p164_l39`, Laures-021), and a point can cover
just one summand while missing the comb (`p183_l14`, Laures-025).

Examples 8.5.4 (printed p. 175) now have supplied proofs for the circle
(`example_8_5_4_circle`) and the symmetric group on three letters
(`example_8_5_4_symmetric`). Winding gives the image subgroup of each
circle model. The three point stabilizers give distinct but isomorphic
orbits with trivial automorphisms. The finite arrow count `p182_l24`
is corrected (Laures-024): the correction and counterexample
distinguish positive target index from the real cover at index zero.

Example 8.5.15 (printed p. 180) is proved. The [spin map](Chapter08/SpinCover.lean)
(`example_8_5_15_spin`) is the universal covering of the rotation group.
The [icosahedral rotations](Chapter08/IcosahedralGroup.lean) form the
alternating group on five letters (`p187_l33`). Their lift of order 120
acts freely on the three-sphere. The [quotient](Chapter08/Poincare.lean)
has that lift as its fundamental group (`p187_l35`), and its coverings
are classified by maps from the sphere (`p187_l37`).

Remark 8.5.10 (`p184_l40`, printed p. 177) is proved with "trivial" meaning a
product with a discrete fiber: a nonempty space with only trivial coverings has
a trivial fundamental group whenever it has a universal covering. Our first
reading allowed a different sheet count over each component (Laures-026, a
misreading of ours).

The [tree of Figure 8.8](Chapter08/WedgeTree.lean) (`figure_8_8`, p. 178) is
built from the words in two letters and proved to be the universal cover of the
wedge of two circles. The analogy with field theory (`p188_l18`, p. 181) is made
precise as an [equivalence](Chapter08/EtaleAlgebras.lean) between finite étale
algebras and finite continuous Galois sets. No record is open.

Chapter09 covers local products, structure groups and gluing, principal
and associated bundles, discrete actions and monodromy, linear charts,
and cubical lifting. Exercises 149–160 have 14 exercise records, all
proved. The three identities in 149 are counted separately.
Exercise 153 includes the pullback statement despite its caption. The
lens calculation in 157 uses positive order. The supplied
[signed-modulus proof](Chapter09/Lens.lean) for Example 9.3.4
(`example_9_3_4_modulus`, p. 195) treats both signs for nonzero order.
The unrestricted claim is corrected (Laures-028): even under totalized division
the integer generator at zero fixes a sphere point.
In [Exercise 160](Chapter09/Hopf.lean)
(`exercise_9_5_160`, p. 205), affine coordinates identify the projective
line with the two-sphere. The phase charts and exact sequence give the
inverse of the homomorphism induced by the Hopf projection.

The supplied proof on printed p. 197 (`p204_l16`) transports addition and
scalar multiplication along a chart at each point. Linear transitions
make all the original charts linear for the resulting fiber structures.
The supplied proofs on printed p. 198 (`p205_l06`, `p205_l06_tensor`,
`p205_l06_dual`, `p205_l06_hom`, `p205_l07`) construct direct sums,
tensor products, duals, Hom-bundles and exterior powers by gluing frames.

The supplied [doubled-line example](Chapter09/DoubledLine.lean) on
printed p. 198 (`p205_l10`, `p205_l12`, `p205_l40`) distinguishes three
obstructions: changing sign, a degenerate pairing at one origin, and
the impossibility of locally constant transitions. The base here is
not Hausdorff. The compact Hausdorff assumption belongs to the later
classification statement, not to Definition 9.4.1.

The supplied construction for Figure 9.4 on printed p. 199 (`figure_9_4`)
exchanges the endpoints of each radial segment and reflects time. This
is a homeomorphism of the whole cube, not an inclusion of its sides
into its bottom as printed in Remark 9.5.2 (Laures-031).

The supplied proof of local-to-global lifting on printed p. 200 (`p207_l12`)
uses the finite time slabs of the bundle proof. Reading each local lift
at time zero where the front does not advance makes the lifts agree
without assuming uniqueness or product charts.

On printed pp. 203–204 the proofs for the fibration sequence
(`theorem_9_5_9`) construct the connecting map and compare its lifts
(`p210_l08`, `figure_9_6`), check pullback naturality (`p210_l10`) and
prove exactness at the fiber, total space and base (`p210_l18`,
`p210_l19`, `figure_9_7`). For the based path fibration (`example_9_5_10`),
prefix paths also give injectivity at the pointed-set end.

In Example 9.1.5 (`p192_l32`, p. 185), the supplied
[nontriviality proof](Chapter09/Reflections.lean) rules out a product
chart by the noncommuting deck transformations of the plane cover.

The [associated-cover functor](Chapter09/DeckAssociation.lean)
(`p200_l09`, p. 193) recovers labels by evaluation on the universal
cover. The [sphere argument](Chapter09/SphereConnectivity.lean)
(`p211_l31`, p. 204) deforms each cube relative to its boundary to one
whose directions contract to the basepoint.

Five statements are corrected (Laures-027 to Laures-031): continuity of the
inverse family, the lens modulus, the tautological bundle over the spheres, the
Möbius strip as its disk bundle, and the inclusion in Remark 9.5.2.

Attaching disks gives a cofibration (`p211_l25`, p. 204), and an acyclic
cofibration lifts against every Serre fibration (`p211_l25_acyclic`). The
[suspension homomorphism](Chapter09/SuspensionGroups.lean) (`p212_l14`,
p. 205) agrees with the suspension of sphere maps in `p211_l35`.

The [orthonormal frames](Chapter09/FrameBundle.lean) form a principal
orthogonal bundle over the Grassmannian (`example_9_2_3_frames`, p. 190).
The [tautological bundle](Chapter09/TautologicalBundle.lean) is associated
to it (`p204_l32`, p. 197). The
[classification](Chapter09/Classification.lean) on printed p. 198
(`p205_l26`, `p205_l29`, `p205_l30`, `p205_l31`) is proved for compact
Hausdorff bases, with uniqueness after enlarging the ambient space.

The 12 open records are degree in the sphere dimension, two stabilization
statements and the nine stable stems.

Chapter10 covers descent on open sets, stalks and étalé realization, the
sheaf equivalence, geometric sheafification and inverse image, and the
supplement on structured sheaves. Exercises 161–170 have 17 records: 15
proved and two direct references. Exercise 161 separates
the two objectwise constructions and their gluing behavior; 167 has two
directions; 169 has separate records for both sheaves and both spaces.

No record is open. Eight statements are corrected (Laures-032 to Laures-038):
the misplaced product index, the category of local morphisms, both reversed
skyscraper tests, an unshrunk germ representative, the order in the abstract
counit, the category in the sheafification Hom formula and the missing step
after projection in the inverse-image counit.

Chapter11 covers ordinal presentations, simplicial sets and exponentials,
the realization–singular adjunction, triangulation of products, the lifting
and mapping-space supplements, and the Outlook. Exercises 171–175 have nine
records, all proved, including the boundary description and homeomorphism for
174 and the filtration, labels, pushout and realization for 175.

The proof of the groupoid sum on printed p. 236 (`p241_l12`) splits
the realization into the full subgroupoids and sums the homotopies from
the representative automorphism groups. On p. 237, `p242_l31_poset` and
`p242_l31_counterexample` isolate the empty intersection obstruction for
the literal poset, not the ordered nerve.

Two supplied proofs on printed p. 231 address weak equivalences. For
`p236_l04` a moving base point traces a path along which the cubical
extension transports loops and relative homotopies. For `p236_l07` the
two branches of the sine space account for all components, and every
positive-dimensional based cube contracts inside its own branch.

The supplied [extension proof](Chapter11/GeneratorExtension.lean) for
Corollary 11.1.4 (`corollary_11_1_4_exists`, printed p. 221) lifts the
ordered image words and proves that all representatives give the same
map in the category presented by the relations. This complements the
earlier uniqueness proof.

On printed p. 228 the [cell-complex construction](Chapter11/DiskCells.lean)
(`p233_l09_topological`) follows Exercise 175. It changes the realized
attaching pairs to disks with their rims and realizes the whole skeletal
colimit. The supplied [separation proof](Chapter11/Separation.lean)
(`p233_l10`) instead uses the common refinement from the product argument
on p. 229. Moving its cuts together gives two incompatible majority
conditions on labels, proving Hausdorffness directly.

The comparison of fibrations on printed pp. 231–232 (`p236_l35`) is proved in
[SingularFibrations](Chapter11/SingularFibrations.lean): a map is a Serre
fibration exactly when its singular map has the horn lifting property.

Seven statements are corrected: two claims about the grid in the product
argument (Laures-039 and Laures-040), the printed horn test (Laures-041),
recovery of the mapping space after realization (Laures-043), a second
free-group operation in the chain formula (Laures-044), the empty point
resolution (Laures-045) and the nerve of a cover with an empty intersection
(Laures-046).

The Whitehead theorem (`p236_l08`, p. 231) uses the two lifting properties of
Chapter09. Homotopy invariance of the realized linearization (`p239_l20`,
p. 234) comes from a simplicial homotopy on singular chains.

For a groupoid, the fundamental group of the realized nerve at an object is the
object's automorphism group (`p241_l08`, p. 236). The
[proof](Chapter11/GroupoidLoops.lean) covers the component by the realization of
the arrows out of that object.

Five records are open. The dimension in the identification of a horn with the
bottom of a cylinder is wrong (`p236_l37`, Laures-042), but the corrected
identification is not proved yet. The others are the comparison of homotopy
theories in §11.1, one weak-equivalence theorem in §11.2, and two Outlook
statements: the homology comparison for linearization and the nerve theorem for
suitable covers.

## Final reconciliation

The inventory spans all eleven chapters (PDF 12–242), including the
Outlook. There is no next chapter. The 34 open and 54 corrected records in
`coverage/manifest.json` have matching entries in `coverage/issues.json`,
which also records 79 exclusions.

All 175 numbered exercises occur. Their 299 records comprise 288 proved, two
direct references, eight corrected and one open. By label, 165 exercises are
proved in full, two are references (163 and 164), seven are corrected (4, 12,
52, 53, 70, 75 and 102) and one has an open part (29).
Counterexamples and repairs are not additional
exercise labels. The [default build](../../BUILD.md) includes Laures.
