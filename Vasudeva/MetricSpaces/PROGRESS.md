# Formalization progress

Satish Shirali and Harkrishan L. Vasudeva, *Metric Spaces* (2006).
**Lean was not run and the proofs remain unverified.** `Vasudeva` is an
opt-in draft library, not a default build target. Counts describe source
records, not successful proof checks.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 0.1 | 17 | 8 | 1 | 26 |
| 0.2 | 4 | 2 | 1 | 7 |
| 0.3 | 19 | 1 | 1 | 21 |
| 0.4 | 13 | 1 | 0 | 14 |
| 0.5 | 10 | 1 | 0 | 11 |
| 0.6 | 10 | 0 | 0 | 10 |
| 0.7 | 9 | 0 | 0 | 9 |
| 0.8 | 28 | 0 | 1 | 29 |
| 0.9 | 15 | 1 | 0 | 16 |
| 0.10 | 15 | 1 | 0 | 16 |
| 0.11 | 17 | 0 | 4 | 21 |
| Chapter00, PDF 8–29, printed 1–22 | 157 | 15 | 8 | 180 |
| 1.1 | 12 | 0 | 0 | 12 |
| 1.2 | 44 | 0 | 2 | 46 |
| 1.3 | 21 | 1 | 1 | 23 |
| 1.4 | 47 | 0 | 0 | 47 |
| 1.5 | 16 | 0 | 0 | 16 |
| 1.6 | 43 | 0 | 2 | 45 |
| Chapter01, PDF 30–70, printed 23–63 | 183 | 1 | 5 | 189 |
| 2.1 | 89 | 4 | 1 | 94 |
| 2.2 | 13 | 1 | 0 | 14 |
| 2.3 | 48 | 0 | 2 | 50 |
| 2.4 | 68 | 1 | 5 | 74 |
| 2.5 | 47 | 0 | 4 | 51 |
| Chapter02, PDF 71–109, printed 64–102 | 265 | 6 | 12 | 283 |
| 3.1 | 17 | 6 | 1 | 24 |
| 3.2 | 17 | 1 | 1 | 19 |
| 3.3 | 6 | 1 | 0 | 7 |
| 3.4 | 19 | 4 | 0 | 23 |
| 3.5 | 22 | 1 | 1 | 24 |
| 3.6 | 37 | 1 | 2 | 40 |
| 3.7 | 32 | 1 | 2 | 35 |
| 3.8 | 72 | 3 | 6 | 81 |
| Chapter03, PDF 110–162, printed 103–155 | 222 | 18 | 13 | 253 |
| 4.1 | 52 | 8 | 3 | 63 |
| 4.2 | 11 | 3 | 1 | 15 |
| 4.3 | 15 | 2 | 0 | 17 |
| 4.4 | 18 | 1 | 1 | 20 |
| Chapter04, PDF 163–176, printed 156–169 | 96 | 14 | 5 | 115 |
| 5.1 (including introduction) | 38 | 15 | 1 | 54 |
| 5.2 | 12 | 9 | 1 | 22 |
| 5.3 | 12 | 4 | 1 | 17 |
| 5.4 | 15 | 2 | 2 | 19 |
| 5.5 | 27 | 4 | 2 | 33 |
| 5.6 | 54 | 2 | 3 | 59 |
| Chapter05, PDF 177–207, printed 170–200 | 158 | 36 | 10 | 204 |
| 6.1 | 13 | 3 | 1 | 17 |
| 6.2 | 22 | 7 | 2 | 31 |
| 6.3 | 27 | 2 | 1 | 30 |
| 6.4 | 17 | 1 | 0 | 18 |
| 6.5 | 23 | 4 | 1 | 28 |
| Chapter06, PDF 208–224, printed 201–217 | 102 | 17 | 5 | 124 |
| Book, PDF 8–224, printed 1–217 | 1183 | 107 | 58 | 1348 |

## Chapter 0

The 22 rendered pages include no separate exercise set. Inline checks are
recorded with their statements, including the class partition, imaginary
unit square, uniqueness of limits, rational convergence and boundedness,
field operations and positive-sequence arithmetic. Drafts cover all 25
numbered propositions, three corollaries, two theorems and Remark 0.11.7.

Eight original claims remain open, not counted as solved by their
refutations. They concern direct images of intersections, empty partition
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

Five original claims remain open, each linked to a counterexample. The
area metric needs distinct endpoints and the reciprocal compression
formula needs a positive input. Constant functions refute a blanket
nonmetrizability claim for pointwise convergence. The hints to 2 and 6
need, respectively, at least two coordinates and a translation that
leaves zero fixed. The exercise drafts account for those exceptions.
No Lean elaboration, compilation or tests were run.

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
restrictions recorded in `coverage/issues.json`.

Twelve literal claims remain open. The issues concern singleton
intervals, empty traces, the wrong complement in a density test, two
endpoint arguments, the geometry of a perturbation, two oscillation
estimates, coincident centers, the ternary grid offset, the complement
of an open set and the empty open set. The refutations and replacement
arguments are distinct from the originals. **No Lean elaboration,
compilation or tests were run.** In particular, the series and
variable-order derivative proofs are unverified drafts.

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
11 and the forward implication in 18 have open originals, separate
refutations and corrected formulations. Other entries include the
affine interpolation hint, both category arguments for 24, its double
limit, the two integral operators and the exact integration threshold.

Thirteen original claims remain open. In addition to the three exercise
statements they concern a closure identity, one-sided endpoint limits,
surjectivity of an isometry, an inverse-tangent cutoff, singleton
intervals, two strict diagonal inequalities, a zero field bound, a
missing root and a negative bound on an empty domain. See
`coverage/issues.json` for the corresponding witnesses and repairs.
**No Lean elaboration, compilation or tests were run.** These are
unverified proof drafts, including the extension and iteration arguments.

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

Five items remain open. Four have separate refutations and repairs:
the clopen set and the indexing family must be nonempty, the fan ball
must avoid the vertex, and Exercise 4 needs distinct points. The general
finite-dimensional Brouwer fixed-point assertion in Remark 4.1.12(ii)
has no draft proof. **Lean was not run and the proofs remain unverified.**
No elaboration, compilation or tests were run.

## Chapter 5

The 31 rendered pages cover finite subcovers, nets and subsequences,
closed intersections, countable and local compactness, continuous
images, Arzelà–Ascoli and the uniform tail criterion. Inline drafts
include the grid and lattice constructions, the separated coordinate
vectors, geometric ball chains, isolating covers, compact exhaustions
and the finite-sample argument. Equations 5.1–5.9 have separate records.

All 25 end exercises are inventoried in 31 exercise records: 28
implemented, two referenced and one open. The three Dini counterexamples,
the two requests in 11, and the bounds and failures in 22 and 23 are
separate. Exercise 9 as printed does not define a metric. Its diagonal
counterexample and the result for the usual uniform distance are separate
from the open exercise.

The other nine open claims concern a one-cell subdivision, finite
bounded sets, extrema of the empty set, two distance-neighborhood
arguments, an empty-interval cover, truncation outside the original
set, stationary iterates and endpoint order in a mean-value hint.
Each has a refutation and a repair in `coverage/issues.json`.
**Lean was not run and the proofs remain unverified.** No elaboration,
compilation or tests were run.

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
the three parts of 5 are separate. The five open claims are outside
the exercise tasks. They concern duplicated free factors, the space in
which a preimage is open, an omitted modulus, a strict margin bound and
possible divergence of the distance series in the remark after Exercise
6. Each has a separate counterexample and a corrected statement.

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
- **Exercises:** 146 implemented, ten referenced and four open end
  exercise records. The open originals are 3.8.9, 3.8.11, the forward
  implication of 3.8.18 and 5.6.9. Two additional inline exercises in
  Chapter 1 (`p042_l08`, `p044_l25`) bring the manifest's `exercise`
  count to 162.
- **Gaps:** the 58 open records match `coverage/issues.json`. Of these,
  57 link to counterexamples; 56 also link to corrections. The broad
  pointwise nonmetrizability claim `p051_l01` has no general replacement.
  The remaining proof gap is the higher-dimensional fixed-point result
  in Remark 4.1.12(ii). The 28 resolved notes and 36 exclusions are not
  additional manifest records.

**Next:** no further chapter pages. PDF 225–229 is reference material.
The book remains opt-in. **Lean was not run and the proofs remain
unverified.** No elaboration, compilation, tests or CI were run.
