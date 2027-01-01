# Formalization progress

Gerd Laures and Markus Szymik, *A Basic Course in Topology* (2025).
The source pass produced unverified drafts. Counts are source-item
records, not proof checks. Separate counterexamples and corrections do not
close a false original statement.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 1.1 | 58 | 3 | 1 | 62 |
| 1.2 | 34 | 4 | 1 | 39 |
| 1.3 | 32 | 3 | 0 | 35 |
| 1.4 | 26 | 14 | 0 | 40 |
| Chapter01, PDF 12–28, printed 1–17 | 150 | 24 | 2 | 176 |
| 2.1 | 25 | 2 | 1 | 28 |
| 2.2 | 28 | 0 | 0 | 28 |
| 2.3 | 14 | 0 | 0 | 14 |
| 2.4 | 59 | 5 | 6 | 70 |
| Chapter02, PDF 29–49, printed 19–39 | 126 | 7 | 7 | 140 |
| 3.1 | 44 | 2 | 5 | 51 |
| 3.2 | 75 | 3 | 7 | 85 |
| Chapter03, PDF 50–62, printed 41–53 | 119 | 5 | 12 | 136 |
| 4.1 | 72 | 3 | 4 | 79 |
| 4.2 | 27 | 0 | 0 | 27 |
| 4.3 | 29 | 0 | 1 | 30 |
| 4.4 | 32 | 2 | 0 | 34 |
| 4.5 | 52 | 2 | 3 | 57 |
| Chapter04, PDF 63–92, printed 55–84 | 212 | 7 | 8 | 227 |
| 5.1 | 47 | 7 | 1 | 55 |
| 5.2 | 71 | 4 | 5 | 80 |
| 5.3 | 42 | 1 | 0 | 43 |
| Chapter05, PDF 93–108, printed 85–100 | 160 | 12 | 6 | 178 |
| 6.1 | 26 | 4 | 0 | 30 |
| 6.2 | 48 | 5 | 1 | 54 |
| 6.3 | 50 | 8 | 4 | 62 |
| 6.4 | 58 | 1 | 1 | 60 |
| Chapter06, PDF 109–133, printed 101–125 | 182 | 18 | 6 | 206 |
| 7.1 | 63 | 13 | 0 | 76 |
| 7.2 | 60 | 6 | 1 | 67 |
| 7.3 | 67 | 2 | 24 | 93 |
| Chapter07, PDF 134–161, printed 127–154 | 190 | 21 | 25 | 236 |
| 8.1 | 68 | 5 | 4 | 77 |
| 8.2 | 13 | 1 | 0 | 14 |
| 8.3 | 22 | 5 | 0 | 27 |
| 8.4 | 26 | 1 | 0 | 27 |
| 8.5 | 76 | 1 | 6 | 83 |
| Chapter08, PDF 162–189, printed 155–182 | 205 | 13 | 10 | 228 |
| 9.1 | 48 | 2 | 1 | 51 |
| 9.2 | 28 | 1 | 1 | 30 |
| 9.3 | 17 | 7 | 1 | 25 |
| 9.4 | 29 | 3 | 7 | 39 |
| 9.5 | 36 | 0 | 16 | 52 |
| Chapter09, PDF 190–212, printed 183–205 | 158 | 13 | 26 | 197 |
| 10.1 | 26 | 8 | 2 | 36 |
| 10.2 | 32 | 6 | 4 | 42 |
| 10.3 | 24 | 5 | 2 | 31 |
| Chapter10, PDF 213–223, printed 207–217 | 82 | 19 | 8 | 109 |
| 11.1 | 21 | 19 | 1 | 41 |
| 11.2 | 64 | 16 | 8 | 88 |
| 11.3 (Outlook) | 43 | 15 | 7 | 65 |
| Chapter11, PDF 224–242, printed 219–237 | 128 | 50 | 16 | 194 |
| Book total | 1712 | 189 | 126 | 2027 |

Chapter01 includes the four sections, supplements, figure claims and Exercises
1–23, including all lettered and primed parts. Of 54 records classified as
exercises, 52 have draft solutions and two retain the original statements as
open. The following are recorded with refutations and repairs:

- Exercise 4: the circle restriction is twice the unit discrete distance.
  It induces the discrete topology. Both requested local bases are included.
- Exercise 12: the proposed unions miss the full singleton space. The
  corrected construction uses the usual ray subbasis.

Chapter02 covers the universal properties of induced and coinduced
topologies, products, pullbacks, sums, identifications and pushouts, with
the cell and surgery supplements. Exercises 24–48 have 37 exercise records:
36 drafts and one open (29, the planar alphabet classification). The six
other gaps concern surgery dimension,
the sphere-to-torus construction, bounding manifolds, three- and
four-dimensional presentations, and the smooth exotic-sphere claim.
Exercise 45's topological result is separate from that smooth claim.
The supplied embeddings for `figure_2_2` and `figure_2_3` in
`Chapter02/Knots.lean` now have exhaustive overpass tables. These
realize the diagrams; they do not classify the complements in Chapter03.

Chapter03 covers connectedness, components, local connectedness, separation
and extension, including the dyadic and series constructions, complements
and the regularity supplement. Exercises 49–63 have 23 exercise records:
21 drafts and two open originals (52 and 53), both with counterexamples
and repaired equivalences. The twelve open records consist of:

- Five empty cases in 3.1: the connectedness tests, intervals, unions,
  and Exercises 52 and 53.
- Three qualifications for decompositions and metric separators: continuity
  of the summand source, availability of separators for a finite cover,
  and nonempty sets for the real distance quotient.
- Two assertions about knot complements. The general failure of complement
  invariance is addressed independently by a planar example.
- Two claims made with the unrestricted complete regularity definition.
  The nonnormal example and cube criterion use the corrected convention.

Chapter04 covers compactness, proper maps, products and filters, mapping
spaces, locally-compactly generated spaces and weak Hausdorff reflection.
Exercises 64–81 have 29 exercise records, 26 with unverified drafts. Eight
original statements or proof steps remain open, with separate repairs:

- A supremal clearance need not give a Lebesgue radius at equality.
- The converse in Exercise 70 and the two conclusions of Exercise 75 need
  an inhabited product. A single empty factor hides arbitrary bad factors.
- The extension statement for the evaluation closure needs a Hausdorff
  target if compactness otherwise means only the cover condition.
- The reciprocal probe's printed argument, the first factor's claimed
  local compactness, and the two-point argument read with disjoint
  neighborhoods need the qualifications in the issue ledger.

Chapter05 covers continuous actions, coset and orbit spaces, orthonormal
frames, Grassmannians, fixed loci, Weyl groups and proper actions. Exercises
82–98 have 29 exercise records, all with unverified drafts, including the
flag stabilizers, the two origin charts and descent of properness.
The supplied [inversion proof](Chapter05/SmoothInversion.lean) for
Remark 5.1.3 (`p094_l35`) applies the implicit function theorem at the
identity without assuming continuity of inversion. The supplied
[symmetric product proof](Chapter05/SymmetricCircle.lean) on p. 95
(`p103_l25_higher`) splits off the circle using doubled phases, then
compares fundamental groups in degrees at least two. Six records remain open:

- Existence of faithful finite-dimensional representations of compact Lie groups.
- A projective dimension mismatch, with a separate corrected phase criterion.
- Four symmetric-product items: the complex homeomorphism, its misindexed
  formula, the unqualified real non-homeomorphism claim and the simplex
  fibers of the circle projection. The two counterexamples remain separate.

Chapter06 covers paths and loops, Moore composition, the path-component
functor, open-cover gluing, homotopy classes, circle lifting and degree,
the disk fixed point theorem, the mapping-space splitting, winding and
rotation. Exercises 99–110 have 23 unverified drafts in 24 exercise
records. All five numbered parts of 100 are included, with products,
pullbacks, sums and pushouts treated separately. Six source items remain open:

- Theorem 6.2.2, the convex-set assertion and Exercise 102 need nonempty
  carriers, sets or domains respectively. Each has a counterexample and
  a separate corrected draft.
- The nonstandard knot-complement assertion and its stable version in
  the note to Exercise 105 are unresolved. The standard inclusion is
  treated separately.
- A compact-open image equality in the proof of 6.4.11 fails for a
  singleton test. The draft supplies a counterexample and proves the
  homeomorphism by continuous path lifting instead.

Chapter07 covers path groupoids, basepoint transport, higher loops, the
three van Kampen statements, free products, cell attachments, and selected
space and presentation computations. Exercises 111–126 have 28 unverified
drafts in 31 exercise records. The three open exercise records occur in 7.3:

- 124: the diagonal cut and regluing to the two-crosscap surface.
  The change of generators does not give this homeomorphism.
- 125: applying annular gluing to the connected sum of tori.
- 126: identifying the open collars and the induced maps for the two solid
  tori. The group pushout calculation is separate from its geometric input.

The supplied [infinite-stage proof](Chapter07/InfiniteProjective.lean)
for Exercise 123 (`exercise_7_3_123_infinite`, p. 153) uses compactness
of both the interval and the homotopy square. Each map factors continuously
through a finite projective stage. This draft awaits Lean CI.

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
exponents of a reduced word from the endpoint over the origin.

The other 22 open items include functorial realization of arbitrary groups,
graph and punctured-plane comparisons, geometric surface presentations
and classification, the based torus kernel and mapping classes,
and lens spaces and general three-manifold splittings. The translation
homomorphism claim retains its original open record, with a counterexample
and a separate homeomorphism statement. No Lean elaboration or compilation
was run; implemented records denote drafts only.

Chapter08 covers local charts and operations, lifting, monodromy, realization
of transport systems, regular and universal covers, and the pointed and
Galois correspondences. Exercises 127–148 have 31 unverified drafts in 32
exercise records. Exercise 147 remains open: the two-handle presentation
gives fifteen inequivalent double orbits, but the geometric surface group
identification remains open in Chapter07.

The supplied [self-cover constructions](Chapter08/KleinTriples.lean)
for Figure 8.7 (`figure_8_7`, p. 167) stretch one plane coordinate at a
time and track the endpoints of both generators. The [action comparison](Chapter08/KleinActions.lean)
realizes the reverse cycle as a deck transformation in Example 8.5.9
(`example_8_5_9_triple`, p. 177) and rules out any further path-connected
three-sheeted covers in Exercise 145 (`exercise_8_5_145_exhaustive`, p. 182).

In the Riemann surface supplement (printed p. 161), the supplied proof
of `p168_l15` restricts a local analytic inverse to the coordinate axis.
The analogous argument works for either nonzero partial derivative.
The necessity claim `p168_l14` remains open as printed: even a line
can be given by an equation with both partials zero everywhere on it.

Three further supplied counterexamples keep the printed claims open: inversion
has one sheet (`p163_l32_signed`), the identity's whole-circle chart
does not trivialize squaring (`p164_l39`), and a point can cover just
one summand while missing the comb (`p183_l14`). The escaping branch
at `p168_l16` is an existing proof now linked from the issue register.

Examples 8.5.4 (printed p. 175) now have supplied proofs for the circle
(`example_8_5_4_circle`) and the symmetric group on three letters
(`example_8_5_4_symmetric`). Winding gives the image subgroup of each
circle model. The three point stabilizers give distinct but isomorphic
orbits with trivial automorphisms. The finite arrow count `p182_l24`
remains open as printed: the separate correction and counterexample
distinguish positive target index from the real cover at index zero.

Example 8.5.15 (printed p. 180) is proved. The [spin map](Chapter08/SpinCover.lean)
(`example_8_5_15_spin`) is the universal covering of the rotation group.
The [icosahedral rotations](Chapter08/IcosahedralGroup.lean) form the
alternating group on five letters (`p187_l33`). Their lift of order 120
acts freely on the three-sphere. The [quotient](Chapter08/Poincare.lean)
has that lift as its fundamental group (`p187_l35`), and its coverings
are classified by maps from the sphere (`p187_l37`).

The nine open non-exercise records concern the signed sheet count, the
scope of the composition chart, complex regularity and branching, the
zero-index count, the local and connectedness
qualifications for quotient and universal
covers, the four-valent tree, and
the precise category for the algebraic analogy. The ledger separates
corrections and finite action calculations from their original claims.

Chapter09 covers local products, structure groups and gluing, principal
and associated bundles, discrete actions and monodromy, linear charts,
and cubical lifting. Exercises 149–160 have unverified drafts for all 14
exercise records. The three identities in 149 are counted separately.
Exercise 153 includes the pullback statement despite its caption. The
lens calculation in 157 uses positive order. The supplied
[signed-modulus proof](Chapter09/Lens.lean) for Example 9.3.4
(`example_9_3_4_modulus`, p. 195) treats both signs for nonzero order.
The unrestricted claim stays open: even under totalized division the
integer generator at zero fixes a sphere point. Both drafts await Lean CI.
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
into its bottom as printed in Remark 9.5.2.

The supplied proof of local-to-global lifting on printed p. 200 (`p207_l12`)
uses the finite time slabs of the bundle proof. Reading each local lift
at time zero where the front does not advance makes the lifts agree
without assuming uniqueness or product charts.

On printed pp. 203–204 the drafts for the fibration sequence
(`theorem_9_5_9`) construct the connecting map and compare its lifts
(`p210_l08`, `figure_9_6`), check pullback naturality (`p210_l10`) and
prove exactness at the fiber, total space and base (`p210_l18`,
`p210_l19`, `figure_9_7`). For the based path fibration (`example_9_5_10`),
prefix paths also give injectivity at the pointed-set end. All eight
records compiled in [the full build on `73e1be18`](https://github.com/wsollers/formalized-mathematics/actions/runs/52717347490).

In Example 9.1.5 (`p192_l32`, p. 185), the supplied
[nontriviality proof](Chapter09/Reflections.lean) rules out a product
chart by the noncommuting deck transformations of the plane cover.

The [associated-cover functor](Chapter09/DeckAssociation.lean)
(`p200_l09`, p. 193) recovers labels by evaluation on the universal
cover. The [sphere argument](Chapter09/SphereConnectivity.lean)
(`p211_l31`, p. 204) deforms each cube relative to its boundary to one
whose directions contract to the basepoint. These drafts await Lean CI.

The 26 open items include continuity of inverse families, the frame
projection, bundle classification, the printed inclusion in
Remark 9.5.2, cofibrations, degree in the sphere dimension, stabilization
and the nine stable stems. The ledger distinguishes ill-typed printed
formulas from corrections and counterexamples.

Chapter10 covers descent on open sets, stalks and étalé realization, the
sheaf equivalence, geometric sheafification and inverse image, and the
supplement on structured sheaves. Exercises 161–170 have 15 unverified
drafts and two direct references across 17 records. Exercise 161 separates
the two objectwise constructions and their gluing behavior; 167 has two
directions; 169 has separate records for both sheaves and both spaces.

The eight open originals concern the misplaced product index, the category
of local morphisms, both reversed skyscraper tests, an unshrunk germ
representative, the order in the abstract counit, the category in the
sheafification Hom formula and the missing step after projection in the
inverse-image counit. Corrections are separate from these records.
Lean was not run and the proofs remain unverified.

Chapter11 covers ordinal presentations, simplicial sets and exponentials,
the realization–singular adjunction, triangulation of products, the lifting
and mapping-space supplements, and the Outlook. Exercises 171–175 have nine
draft records, including the boundary description and homeomorphism for
174 and the filtration, labels, pushout and realization for 175.

The new proof of the groupoid sum on printed p. 236 (`p241_l12`) splits
the realization into the full subgroupoids and sums the homotopies from
the representative automorphism groups. On p. 237, `p242_l31_poset` and
`p242_l31_counterexample` isolate the empty intersection obstruction for
the literal poset, not the ordered nerve. These drafts await Lean CI.

Two supplied proofs on printed p. 231 address weak equivalences. For
`p236_l04` a moving base point traces a path along which the cubical
extension transports loops and relative homotopies. For `p236_l07` the
two branches of the sine space account for all components, and every
positive-dimensional based cube contracts inside its own branch.

The supplied [extension proof](Chapter11/GeneratorExtension.lean) for
Corollary 11.1.4 (`corollary_11_1_4_exists`, printed p. 221) lifts the
ordered image words and proves that all representatives give the same
map in the category presented by the relations. This complements the
earlier uniqueness proof and awaits Lean CI.

On printed p. 228 the [cell-complex construction](Chapter11/DiskCells.lean)
(`p233_l09_topological`) follows Exercise 175. It changes the realized
attaching pairs to disks with their rims and realizes the whole skeletal
colimit. The supplied [separation proof](Chapter11/Separation.lean)
(`p233_l10`) instead uses the common refinement from the product argument
on p. 229. Moving its cuts together gives two incompatible majority
conditions on labels, proving Hausdorffness directly. Both proofs
await confirmation by Lean CI.

Of the 16 open records in Chapter11, one concerns the comparison of
homotopy theories in §11.1. Section 11.2 retains eight: two overbroad
grid claims, two weak-equivalence claims, the printed horn test, the
Serre comparison and its dimension mismatch, and recovery of the actual
mapping space after realization. The seven Outlook gaps concern invariance
and homotopy computations for linearization, a second free-group operation
in the chain formula, the groupoid fundamental group, the empty point
resolution, and two cover-nerve comparisons.

## Final reconciliation

The inventory spans all eleven chapters (PDF 12–242), including the
Outlook. There is no next chapter. The 126 open items in
`coverage/manifest.json` have matching entries in `coverage/issues.json`,
which also records 79 exclusions. The inventory is not a compilation report.

All 175 numbered exercises occur. Their 299 records comprise 284 unverified
drafts, two direct references and 13 open records. Counting a label with
any open part as open gives 161 fully drafted labels, two referenced labels
(163 and 164), and 12 with outstanding parts: 4, 12, 29, 52, 53, 70, 75,
102, 124, 125, 126 and 147. Only Exercise 75
contributes two open records. Counterexamples and repairs are not additional
exercise labels. The [default build](../../BUILD.md) now includes Laures.
