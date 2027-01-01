# Formalization progress

Satish Shirali and Harkrishan L. Vasudeva, *Metric Spaces* (2006).
The source pass was written without running Lean. `Vasudeva` is now part of
the [default build](../../BUILD.md), and CI compiles every module. Counts
describe source records. `corrected` counts printed statements that are wrong,
have an entry in [errata.tex](errata.tex) and have a proved corrected version.
They are neither implemented nor open. Questions still being researched are
marked `waiting` in [OBJECTION.md](OBJECTION.md), and their records stay open.

| Scope | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| 0.1 | 17 | 8 | 1 | 0 | 26 |
| 0.2 | 4 | 2 | 1 | 0 | 7 |
| 0.3 | 19 | 1 | 1 | 0 | 21 |
| 0.4 | 13 | 1 | 0 | 0 | 14 |
| 0.5 | 10 | 1 | 0 | 0 | 11 |
| 0.6 | 10 | 0 | 0 | 0 | 10 |
| 0.7 | 9 | 0 | 0 | 0 | 9 |
| 0.8 | 28 | 0 | 1 | 0 | 29 |
| 0.9 | 15 | 1 | 0 | 0 | 16 |
| 0.10 | 15 | 1 | 0 | 0 | 16 |
| 0.11 | 17 | 0 | 4 | 0 | 21 |
| Chapter00, PDF 8–29, printed 1–22 | 157 | 15 | 8 | 0 | 180 |
| 1.1 | 12 | 0 | 0 | 0 | 12 |
| 1.2 | 44 | 0 | 1 | 1 | 46 |
| 1.3 | 21 | 1 | 0 | 1 | 23 |
| 1.4 | 47 | 0 | 0 | 0 | 47 |
| 1.5 | 16 | 0 | 0 | 0 | 16 |
| 1.6 | 43 | 0 | 2 | 0 | 45 |
| Chapter01, PDF 30–70, printed 23–63 | 183 | 1 | 3 | 2 | 189 |
| 2.1 | 89 | 4 | 0 | 1 | 94 |
| 2.2 | 13 | 1 | 0 | 0 | 14 |
| 2.3 | 48 | 0 | 2 | 0 | 50 |
| 2.4 | 68 | 1 | 5 | 0 | 74 |
| 2.5 | 47 | 0 | 4 | 0 | 51 |
| Chapter02, PDF 71–109, printed 64–102 | 265 | 6 | 11 | 1 | 283 |
| 3.1 | 17 | 6 | 1 | 0 | 24 |
| 3.2 | 17 | 1 | 1 | 0 | 19 |
| 3.3 | 6 | 1 | 0 | 0 | 7 |
| 3.4 | 19 | 4 | 0 | 0 | 23 |
| 3.5 | 22 | 1 | 1 | 0 | 24 |
| 3.6 | 37 | 1 | 1 | 1 | 40 |
| 3.7 | 32 | 1 | 2 | 0 | 35 |
| 3.8 | 72 | 3 | 6 | 0 | 81 |
| Chapter03, PDF 110–162, printed 103–155 | 222 | 18 | 12 | 1 | 253 |
| 4.1 | 53 | 8 | 2 | 0 | 63 |
| 4.2 | 11 | 3 | 1 | 0 | 15 |
| 4.3 | 15 | 2 | 0 | 0 | 17 |
| 4.4 | 18 | 1 | 1 | 0 | 20 |
| Chapter04, PDF 163–176, printed 156–169 | 97 | 14 | 4 | 0 | 115 |
| 5.1 (including introduction) | 38 | 15 | 1 | 0 | 54 |
| 5.2 | 12 | 9 | 1 | 0 | 22 |
| 5.3 | 12 | 4 | 1 | 0 | 17 |
| 5.4 | 15 | 2 | 2 | 0 | 19 |
| 5.5 | 27 | 4 | 2 | 0 | 33 |
| 5.6 | 54 | 2 | 3 | 0 | 59 |
| Chapter05, PDF 177–207, printed 170–200 | 158 | 36 | 10 | 0 | 204 |
| 6.1 | 13 | 3 | 1 | 0 | 17 |
| 6.2 | 22 | 7 | 2 | 0 | 31 |
| 6.3 | 27 | 2 | 1 | 0 | 30 |
| 6.4 | 17 | 1 | 0 | 0 | 18 |
| 6.5 | 23 | 4 | 0 | 1 | 28 |
| Chapter06, PDF 208–224, printed 201–217 | 102 | 17 | 4 | 1 | 124 |
| Book, PDF 8–224, printed 1–217 | 1184 | 107 | 52 | 5 | 1348 |

## Chapter 0

The 22 rendered pages include no separate exercise set. Inline checks are
recorded with their statements, including the class partition, imaginary
unit square, uniqueness of limits, rational convergence and boundedness,
field operations and positive-sequence arithmetic. Drafts cover all 25
numbered propositions, three corollaries, two theorems and Remark 0.11.7.

Eight original claims are corrected (Errata Vasudeva-001 to 008). They concern direct images of intersections, empty partition
blocks, a repeated triangle endpoint, the reciprocal parameter in kernel
decay, the representative tolerance, a strict triangle inequality, upper
bound membership and a strict grid comparison. `coverage/issues.json`
links each to a separate counterexample and a usable correction. The
manifest counts each draft once and excludes helpers and aliases.

## Chapter 1

The 41 rendered pages cover inequalities, metric constructions,
convergence, Cauchy sequences, completeness and completion. Inline tasks
include the pole cases of the chordal triangle, independence of quotient
representatives, uniform convergence of bounded maps, completeness of
bounded sequences, the real chord metric and the converse for the clipped
series. The example labels in 1.3.3 skip (vi); no extra part was inferred.

All 17 end exercises have drafts, split into 26 exercise records.
These distinguish 6(a–c), 7(a–b), both tasks of 9, the five convergence
tests in 15 and both tasks of 17. Independent hint claims and corrections
are separate from these records.

Two original claims remain open, each linked to a counterexample. The
area metric needs distinct endpoints (Vasudeva-009), and constant functions
refute a blanket nonmetrizability claim for pointwise convergence
(Vasudeva-011). Three are corrected. The reciprocal compression
formula needs a positive input (Errata Vasudeva-010). The hints to 2 and 6
(Errata Vasudeva-012 and 013) need, respectively, at least two coordinates and a translation that
leaves zero fixed. The exercise drafts account for those exceptions.

## Chapter 2

The 39 rendered pages cover metric topology, subspaces, countability,
category and the exercises. Inline drafts include the planar ball
figures, interval components and gaps, Cantor's intersection criterion,
rational approximation in function and sequence spaces, nonseparability,
the primitive tower, generic one-sided nondifferentiability, both
nowhere-differentiable series, oscillation and the least-denominator
function.

All 22 end exercises have drafts in 33 exercise records. These split the
two tasks of 2, both parts of 13, all six of 15, both vanishing-order
assertions in 18, both questions in 19 and the three tasks of 22. The
exterior and boundary definitions, additional hint claims and source
exceptions are separate entries. Exercises 3 and 21 require the
restrictions in Errata Vasudeva-021 and 024.

One literal claim remains open, on singleton intervals (Vasudeva-009).
Eleven are corrected (Errata Vasudeva-014 to 024). They concern empty traces, the wrong complement in a density test, two
endpoint arguments, the geometry of a perturbation, two oscillation
estimates, coincident centers, the ternary grid offset, the complement
of an open set and the empty open set. The refutations and replacement
arguments are distinct from the originals.

## Chapter 3

The 53 rendered pages cover continuity, extension, equivalent metrics,
function limits and series, fixed points and integral equations. Inline
work includes the alternate tolerance for squaring, both orders of
compression at zero, inverse cancellation, the closed-image argument,
the Picard estimate on both sides of the initial time and the global
exponential solution. Three figures have separate mathematical records.

All 30 end exercises are indexed in 45 exercise records. These split
the three pasting tasks in 4, both tasks in 7 and 8, all four parts of
12, and the paired questions in 13, 17–19, 21–23 and 30. Exercises 9,
11 and the forward implication in 18 are corrected, with separate
refutations. Other entries include the
affine interpolation hint, both category arguments for 24, its double
limit, the two integral operators and the exact integration threshold.

One original claim remains open, on singleton intervals (Vasudeva-009).
Twelve are corrected (Errata Vasudeva-025 to 034). In addition to the three
exercise statements they concern a closure identity, one-sided endpoint limits,
surjectivity of an isometry, an inverse-tangent cutoff, two strict diagonal inequalities, a zero field bound, a
missing root and a negative bound on an empty domain. See
`coverage/issues.json` for the corresponding witnesses and repairs.

## Chapter 4

The 14 rendered pages cover separations, components, local connectedness
and paths. Inline work includes the interval cuts, two-valued maps, the
fixed-point and endpoint cases, the completed sine graph, the two fan
variants and their components, and path reversal and concatenation.
Three records capture mathematical properties of the figures.

All eight end exercises have drafts in ten exercise records, with 8(a–c)
separate. Hint records include the lobe separation, restriction to a
subset, irrational cut, affine path of continuous functions, infinitely
many detours in the punctured plane, radial projection and the rotation
homeomorphism.

Four items are corrected (Errata Vasudeva-021 and 035 to 037), each with a
separate refutation and repair:
the clopen set and the indexing family must be nonempty, the fan ball
must avoid the vertex, and Exercise 4 needs distinct points. For Brouwer's
fixed-point theorem in Remark 4.1.12(ii) (`remark_4_1_12_ii`), the book
omits the higher-dimensional proof. The supplied proof uses a cubical
parity calculation and radial projection in every finite dimension.

## Chapter 5

The 31 rendered pages cover finite subcovers, nets and subsequences,
closed intersections, countable and local compactness, continuous
images, Arzelà–Ascoli and the uniform tail criterion. Inline drafts
include the grid and lattice constructions, the separated coordinate
vectors, geometric ball chains, isolating covers, compact exhaustions
and the finite-sample argument. Equations 5.1–5.9 have separate records.

All 25 end exercises are inventoried in 31 exercise records: 28
implemented, two referenced and one corrected. The three Dini counterexamples,
the two requests in 11, and the bounds and failures in 22 and 23 are
separate. Exercise 9 as printed does not define a metric. Its diagonal
counterexample and the result for the usual uniform distance are separate
from the printed exercise (Errata Vasudeva-045).

The other nine corrected claims (Errata Vasudeva-029, 038 to 044 and 046)
concern a one-cell subdivision, finite
bounded sets, extrema of the empty set, two distance-neighborhood
arguments, an empty-interval cover, truncation outside the original
set, stationary iterates and endpoint order in a mean-value hint.
Each has a refutation and a repair in `coverage/issues.json`.

## Chapter 6

The 17 rendered pages cover Cartesian products, finite maximum metrics
and their alternatives, the countable weighted metric and the Cantor
set. The 26 numbered items comprise four definitions, one group of
examples, 16 propositions, three remarks, one corollary and one theorem.
The drafts include both figures, equation 6.1, the nested subsequence
and diagonal arguments, middle-third deletion at every level, interval
parity and the single-digit perturbations.

All ten end exercises have drafts or direct references: 11 implemented
and four referenced records. The two tasks in each of 1, 3 and 9 and
the three parts of 5 are separate. Five printed claims outside
the exercise tasks are wrong or doubtful. Four are corrected (Errata
Vasudeva-047 to 050): duplicated free factors, the space in
which a preimage is open, an omitted modulus and a strict margin bound.
The fifth is open (Vasudeva-051): the distance series in the remark after
Exercise 6 may diverge. Each has a separate counterexample and a corrected statement.

## Book reconciliation

The counts below distinguish printed labels from manifest records.
A numbered group can have several statements; conversely, one argument
can account for several displays. The definition in Exercise 4.4.4
is not a separately numbered definition in the source.

| Chapter | Numbered items | Chapter-numbered displays | Figures | End exercises | End exercise records |
|---|---:|---:|---:|---:|---:|
| 0 | 40 | 5 | 0 | 0 | 0 |
| 1 | 35 | 20 | 6 | 17 | 26 |
| 2 | 82 | 4 | 7 | 22 | 33 |
| 3 | 69 | 25 | 3 | 30 | 45 |
| 4 | 34 | 0 | 3 | 8 | 10 |
| 5 | 50 | 9 | 0 | 25 | 31 |
| 6 | 26 | 1 | 2 | 10 | 15 |
| Total | 336 | 64 | 21 | 112 | 160 |

- **Numbered items:** 84 propositions, 84 theorems, 69 definitions,
  50 example groups, 26 remarks, 21 corollaries and two lemmas.
  The manifest represents 335 labels. Remark 2.1.10, a comparison of
  adjacent results, is in `issues.exclusions` rather than counted as a
  new assertion.
- **Displays and figures:** 46 records have kind `equation`. The
  original 0.4 and its repair are indexed as a claim and a correction.
  The remaining 17 displays are covered by their surrounding estimates
  in Chapter 1 and the differential/integral equation arguments for
  3.17–3.23. Counts include both uses of 0.3, 2.3 and 3.19. The printed
  13.13 is indexed as 3.13; there is no 3.14. Thirteen records have kind
  `figure`; all six figures in Chapter 1 and Figures 2.1 and 2.4 are
  represented within their associated results.
- **Exercises:** 146 implemented, ten referenced and four corrected end
  exercise records. The corrected originals are 3.8.9, 3.8.11, the forward
  implication of 3.8.18 and 5.6.9. Two additional inline exercises in
  Chapter 1 (`p042_l08`, `p044_l25`) bring the manifest's `exercise`
  count to 162.
- **Gaps:** all five open and 52 corrected records in
  `coverage/issues.json` link to counterexamples; 56 also link to corrections. The broad
  pointwise nonmetrizability claim `p051_l01` has no general replacement.
  The 29 resolved notes and 36 exclusions are not
  additional manifest records.

**Next:** no further chapter pages. PDF 225–229 is reference material.
