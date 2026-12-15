# Analysis I: coverage

The global Lake build checks the declarations imported by the Tao book root. `Implemented` counts
written definitions and proof scripts. `Referenced` counts reused notions.
`Open` counts original claims not established as stated. Totals count
source records, not distinct problems or independent errors.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 18–29, §§1.1–1.2, including Examples 1.2.1–1.2.13 | 69 | 1 | 6 |
| 2 | PDF 30–49, §§2.1–2.3, Exercises 2.2.1–2.2.6 and 2.3.1–2.3.5 | 155 | 3 | 0 |
| 3 | PDF 50–90, §§3.1–3.6, including all exercises and additional challenges | 305 | 10 | 3 |
| 4 | PDF 91–110, §§4.1–4.4, including all 22 exercises and their subparts | 238 | 7 | 2 |
| 5 | PDF 111–142, opening and §§5.1–5.6, including all 24 exercises and their subparts | 277 | 9 | 7 |
| 6 | PDF 143–171, §§6.1–6.7, including all 35 exercises, subparts and hints | 264 | 6 | 5 |
| 7 | PDF 172–197, §§7.1–7.5, including all 18 exercises, subparts and hints | 211 | 6 | 6 |
| 8 | PDF 198–227, §§8.1–8.5, including all 44 exercises, subparts and hints | 282 | 9 | 5 |
| 9 | PDF 228–267, §§9.1–9.10, including all 44 exercises, subparts and hints | 323 | 20 | 9 |
| 10 | PDF 268–283, §§10.1–10.5, including all 24 exercises, subparts and hints | 135 | 0 | 3 |
| 11 | PDF 284–321, §§11.1–11.10, including all 35 exercises, subparts and hints | 211 | 1 | 6 |
| A | PDF 322–347, §§A.1–A.7, all eight exercises including A.5.1(a–e) | 152 | 9 | 1 |
| B | PDF 348–355, §§B.1–B.2, Exercises B.1.1 and B.2.1–B.2.4 | 79 | 2 | 2 |
| **Total** | **2839 source records** | **2701** | **83** | **55** |

Source traversal ends at PDF 355 (printed 338). There is no next unit.
The [source map](SOURCE.md) treats PDF 1–17 and 356–366 as navigation,
outside the table. The [issues ledger](coverage/issues.json) explains
219 excluded spans within the reviewed units, including nine in B;
these are not source records. `Tao.lean` imports `Tao.Analysis1`, whose
import list reaches all 151 chapter and appendix modules.

Chapter 1 distinguishes an exceptional integral slice and a local power
limit from unrestricted readings. The mixed-partial example needs a scalar
value at the origin; its first partials have coordinate derivatives there
but are not totally differentiable. The last two issues distinguish the
one-sided inverse-cube limits and the two exponents in Example 1.2.12.
The [issues](coverage/issues.json) link to separate corrections and
counterexamples in the [manifest](coverage/manifest.json).

Chapter 2 has no known open source items. The scripts construct successor
chains, recursive operations and the division algorithm, including their
links to ordinary natural arithmetic. Review was textual only.

Chapter 3 covers the elementary set axioms, the refutation of unrestricted
comprehension, maps, families, Cartesian products and finite counting.
The scripts include both recursion arguments in Exercise 3.5.12. Three
original claims remain open, with counterexamples and corrected results:
the sufficiency of the successor laws without induction (PDF 72), the
nonbijectivity claim about the immediately preceding maps (PDF 72), and
Exercise 3.6.8 for an empty source and nonempty target (PDF 89).

Chapter 4 covers the difference and fraction constructions, their
arithmetic and order, rational distance, tolerances, powers and gaps.
Its 247 records include two open originals with separate counterexamples
and corrections. On PDF 95 a negative times a positive is **negative**.
On PDF 110 the third decimal square should be **1.999396**, not 1.99396,
as the calculation in Example 4.4.6 also shows.

Chapter 5 covers printed pages 94–125. Its 293 records include the
completion by rational Cauchy sequences, arithmetic and order on classes,
the grid proof of least upper bounds, roots and rational powers. The
opening transcendence asides have separate proof drafts using exponential
approximation; neither is used to construct the reals.

Seven original readings remain open, all with counterexamples and
corrections. Example 5.1.10 needs **eventual** steadiness. At zero, strict
positivity and the strict reading of increase fail in Lemma 5.6.6(c,e)
and hence also in Exercise 5.6.1(c,e); weak increase holds. On PDF 141,
strict positivity is sufficient but not necessary for power cancellation,
and the negative-numerator argument needs the second denominator `b′`.
There are no separately identified unfinished proof scripts.

Chapter 6 covers printed pages 126–154. Its 275 records include weak
error bounds on integer-indexed sequences, the formal-to-analytic limit
argument, extended extrema, recurrence, completeness, standard limits,
least-index subsequences, Bolzano–Weierstrass and real powers constructed
from rational approximants.

Five original readings remain open with separate obstructions and
corrections. Monotonicity alone does not imply convergence (PDF 155).
The parent stream on PDF 167 omits the earlier sixth term, `0.001`.
On PDF 168 “some” means at least one, not necessarily fewer than all.
The first index in the hint on PDF 169 can select zero, so the reciprocal
construction drops that choice. The power estimate at PDF 170:24 is an
inequality, not an equality. These are not unfinished exercises; no
separate unfinished proof step was identified.

Chapter 7 covers printed pages 155–180. Its 223 records include finite
sums and products, ordered series, comparison and condensation, the two
alternating harmonic sums, rearrangements and the root and ratio tests.
The forward references on PDF 194 include drafts of both the arbitrary
target and divergent permutation constructions.

Six original readings remain open with separate obstructions and
corrections. In the second enumeration, the last object should be `a`
(PDF 175). A zero next term cannot serve as a positive tolerance (185).
The image bound concerns the original cutoff `M` (192), and the signed
rearrangement tends to `L′`, not the absolute sum `L` (193). The second
triple ends with `−1/10` (194). A weak lower bound of one alone permits
unit closeness, but the strict root hypothesis gives strict crossings
(195). No separate unfinished proof step was identified.

Chapter 8 covers printed pages 181–210. Its 296 records include
enumerations, absolutely summable families, Fubini, conditional
rearrangements, Cantor's diagonal, cardinal comparison, selection,
ordered sets, the good-set construction and applications of Zorn.

Four literal readings have obstructions and corrected statements. An
empty union need not be denumerable (PDF 202); support is **at most**
countable (208); divergence to infinity concerns prefixes, not the
limits of existing real tails (212); and orders on `X` compare elements
of `X`, not elements of the space of orders (226).

One proof gap remains: the converse of Exercise 8.4.3 (PDF 219) asks
for choice from the bare existence of reverse injections. The section
version is proved separately. The example showing that an injection
need not choose from the right fibers does not refute the implication.

Chapter 9 covers printed pages 211–250. Its 352 records include relative
limits and sequential envelopes, compactness, one-sided limits, extrema,
intermediate values, monotone inverses, dense rational jumps, uniform
continuity and limits at infinity.

Nine literal readings have separate obstructions and corrections. A
radius of zero is not positive (PDF 233), and a bounded set can be empty
(234). Delete the actual pole at minus one and start the two quotient
streams at one (243). The reciprocal has a singularity at an excluded
point, not a discontinuous domain member (251). The inverse power map
needs its actual image or a larger segment (259). Weak closeness allows
endpoint equality (261), and ordinary continuity needs the input limit
in the domain (263). Uniform continuity on a segment together with
bounded-image preservation implies the segment bound (266). No separate
unfinished proof step was identified in Chapter 9.

Chapter 10 covers printed pages 251–266. Its 138 records include the
punctured slope criterion, Newton approximation, derivative rules, local
extrema, Rolle and mean value arguments, monotonicity, inverse functions,
power laws and both quotient limit rules. The last exercise distinguishes
the derivative at the common zero from convergence of nearby derivatives.

Three literal readings remain open with counterexamples and corrected
statements. Negative integer powers require deletion of zero (PDF 274);
the rational secant limit requires deletion of one (281); and the input
stream in the second quotient proof must approach the common zero `a`
(282). No separate unfinished proof step was identified in Chapter 10.

Chapter 11 covers printed pages 267–304. Its 218 records include the
finite interval partitions, step and Darboux constructions, integrability
criteria, series tests, the rational indicator, Stieltjes increments,
both fundamental theorems, integration by parts and substitution in both
directions. The 21 hint records include the alternative argument for
uniqueness of primitives without assuming an integrable derivative.

Six literal readings remain open, each linked to an obstruction and
correction. On PDF 309 an omitted endpoint of the interval need not be
in the integrator's domain. On 312, extension by zero still works for
one fixed increasing integrator on the larger hull. The staircase
primitive has both relative endpoint derivatives (Example 11.9.2 on
314 and Exercise 11.9.1 on 317). A singleton has no punctured slope
(316). The converse in Exercise 11.9.3 on 317 holds in the interior
but an endpoint jump need not affect the primitive. No separate
unfinished proof step was identified in Chapter 11.

Appendix A covers printed pages 305–330. Its 162 records include the
distinction between syntax and truth, classical connectives, proof
schemata, quantifier order and equality. The proofs use the ordered
ratio test for Proposition A.3.3 and give both mean-value arguments
for Proposition A.6.2. The five games in Exercise A.5.1 have explicit
moves or counterstrategies.

One literal reading remains open (PDF 340): exhaustive examples can
prove a universal statement on a finite type. A Boolean counterexample
and an exact criterion for sufficient coverage are recorded separately.
No separate unfinished proof step was identified in Appendix A.

Appendix B covers printed pages 331–338. Its 83 records include the
positive-integer uniqueness argument, long addition with the last carry,
shifted multiplication rows, signed ratios, absolutely convergent
decimals, both endpoint constructions and the decimal power-set proof.
The two open readings concern the proof on PDF 354, not the existence
theorem: the fractional sum must not count the units place again, and
the whole part of a positive number may be zero. Both have explicit
obstructions and corrections. There is no unfinished Appendix B exercise.

Of the 55 open originals, **54 are readings with separate corrections**.
The one unresolved proof remains `exercise_8_4_3_converse`: deriving
selection from reverse injections alone. The later maximality arguments
use selection or equivalent principles, not a derivation of a section
from such an injection. Neither appendix supplies the missing implication.

Review covered rendered pages, source spans, names, dependencies and
proof text only. The global Lake build now checks the resulting declarations.
