# Remaining work on the four analysis books

All four books have been read through their final mathematical units.
The figures below include proof work since the [initial inventory][snapshot].
The global [Lake build][lake] reaches 878 Lean modules
in the four book directories plus their four book aggregates.
[GitHub Actions][ci] runs that build on each push. A passing build verifies
the statements as formalized. The issue records below track which original
readings still need a proof, a source check, or a comparison of hypotheses.

The [derivative bounds](Zorich/MathematicalAnalysis1/Chapter05/DerivativeBounds.lean)
now cover both sharp first-derivative constants and interpolation between
orders zero and n. Alternating signs force distinct zeros in Exercise 5.3.6(c).
The [series limits](Zorich/MathematicalAnalysis1/Chapter05/SeriesLimits.lean)
include the arcsine expansion and cancellation of the linear terms in Example 5.3.19.
[Exercise 5.3.11(d)](Zorich/MathematicalAnalysis1/Chapter06/Hermite.lean)
uses Rolle's theorem with multiplicities for the Hermite remainder.
The [local expansions](Zorich/MathematicalAnalysis1/Chapter05/TaylorProblems.lean) now include tangent and log-cosine.
For source recovery, start with Bartle and Sherbert's damaged scan on PDF
pages 328 and 344.

| Author and progress notes | Written | Reused | Open | Main issue |
|---|---:|---:|---:|---|
| [Tao][tao] | 2,701 | 83 | 55 | One converse still lacks a proof from the stated assumption. |
| [Zorich][zorich] | 3,374 | 216 | 237 | The unpaired records concern set theory, transcendence, prime counting and non-elementary primitives. |
| [Bridger][bridger] | 2,684 | 216 | 202 | Fourier convergence and the distinction between classical existence and constructive data. |
| [Bartle and Sherbert][bartle] | 3,593 | 116 | 102 | Disputed readings and two scan defects; no separate missing proof identified. |
| **Total** | **12,348** | **631** | **600** | **13,579 source records** |

An open record means the **original reading** has not been established.
It may be false, ambiguous, missing a hypothesis, or genuinely unproved.
A counterexample to one proof step need not refute the theorem. A correction
can solve a different problem. Do not count the 603 records as missing proofs
or as errors by the authors.

## Tao — isolate the assumption in Exercise 8.4.3

[PDF 219, Chapter 8 source][choice] · [Issue records][tao-issues]

Of 55 open originals, 54 have separate corrections. The remaining one,
`exercise_8_4_3_converse`, asks whether the existence of a reverse injection
for every surjection suffices to derive choice.

For a surjection `g : B → A`, an injection `f : A → B` need not satisfy
`g (f a) = a`. For example, take `g` to be the identity on Booleans and
`f` to be negation. This refutes the proposed selection step, **not**
the implication. `SectionsGiveChoice` uses the stronger
assumption that every surjection has a right inverse.

**Next:** Check the intended reading against the exercise and its hint.
Keep the section result separate. For the literal converse, first specify
the choice-free base theory and the exact partition principle. A derivation
must obtain a selection from that principle without invoking `ProductChoice`,
ambient choice or a choice-dependent maximality theorem. If the argument
cannot be justified in that base, leave the converse open.

## Zorich — prioritize reusable arguments

[Chapter and appendix notes][zorich] · [Issue records][zorich-issues] · [Source IDs and files][zorich-manifest]

Of 237 open records, 227 have both an obstruction and a correction.
Exercise 5.7.5(l) has a corrected reading only. The other nine records include proofs and
interpretation questions.

The [choice independence proof](Zorich/MathematicalAnalysis1/Chapter01/ChoiceIndependence.lean)
for `p050_l28` uses two models of the seven numbered principles.
The list omits foundation. A model with pairs of self-singletons
satisfies the first-order schemas but admits no selector for the pairs.
The [number construction](Zorich/MathematicalAnalysis1/Chapter02/InternalFields.lean)
for `p060_l14` transfers satisfiability of the set principles to the
real axioms. It uses the property form of separation from §1.4.2 to
form the sets of fractions, sequence graphs and equivalence classes.
The [Taylor proofs][taylor] recover coefficients on a punctured domain
and establish the one-sided vanishing estimate and Peano theorem.
The [graph studies](Zorich/MathematicalAnalysis1/Chapter05/GraphCharts.lean)
in Exercise 5.4.4(a–c) locate the changes in curvature on the periodic
arcs and prove both vertical tangencies and the oblique asymptote of
the real cube root.
The [iceberg trajectory](Zorich/MathematicalAnalysis1/Chapter05/Curvature.lean)
in Exercise 5.4.9(g) follows the parabola until the normal reaction
vanishes. The free-flight arc clears the ice and reaches the ground.
The [real partial fractions](Zorich/MathematicalAnalysis1/Chapter05/RealFractions.lean)
in (5.173) now include the leading scalar, the polynomial part and
uniqueness of all real numerator coefficients. The
[primitive formula](Zorich/MathematicalAnalysis1/Chapter05/RationalIntegral.lean)
uses the lowered denominator from Proposition 2 and checks all
logarithm arguments and arctangent scales.
[Exercise 5.7.3(d)](Zorich/MathematicalAnalysis1/Chapter05/RadicalIntegral.lean)
uses this formula and a scaled reciprocal substitution to keep the
same coefficient in both quadratics of the third family.
The [coefficient system](Zorich/MathematicalAnalysis1/Chapter05/Ostrogradskii.lean)
of Exercise 5.7.1(c) is invertible on the required degree-bounded
spaces without finding the roots of the denominator. Part (a) has
the proper primitive split and the transcendence proof for every
nonzero residual numerator. The original omits this condition.
The [orbit proofs](Zorich/MathematicalAnalysis1/Chapter05/Planetary.lean)
in Exercise 5.6.7(c) characterize bounded complete noncollision motions
by the focal ellipse and exhibit an unbounded parabolic solution.
The [satellite calculation](Zorich/MathematicalAnalysis1/Chapter05/NaturalProblems.lean)
in Exercise 5.6.1(d) uses the low-orbit speed from §5.1 to bound
the ideal rocket efficiency between 22.844% and 22.845%.
For [Exercise 5.4.8(b)](Zorich/MathematicalAnalysis1/Chapter05/StudyProblems.lean),
a raised endpoint shows that dual continuity alone cannot imply recovery.
The corrected result uses lower semicontinuity of the original function.
[Appendix C][dual] gives an explicit maximizer for `p282_l59`.
[Appendix F][coordinates] puts the given coordinates first in
`exercise_8_6_4_c` and constructs the regular-level charts of `p540_l33`.
For [linear systems](Zorich/MathematicalAnalysis1/Chapter08/Surfaces.lean)
in §8.7 Example 3 (`p539_l43`), the new proof selects free coordinates
on the kernel and appends the equations to form an invertible chart.
For [minimal graphs](Zorich/MathematicalAnalysis1/Chapter08/Legendre.lean)
(`p515_l104`), the first variation and integration by parts give the
equation used in the Legendre transform problem.
For the [rank theorem][rank] (`theorem_8_6_2`), the same coordinate
selection on the derivative range and kernel gives the source chart.
On a product ball the remaining outputs depend only on the first k
variables, so subtraction reduces the map to (8.119).
For `proposition_8_6_1_b`, undoing that subtraction expresses the
discarded components as smooth functions of the selected ones.
In `exercise_8_6_4_e` the supplied correction keeps the given k
functions and requires rank k for the augmented system nearby.
For `proposition_8_6_2` a linear shear supplies a principal pivot, so
restoring one input coordinate at a time yields an elementary
factorization on a common neighborhood.
The [rotating glass](Zorich/MathematicalAnalysis1/Chapter08/RotatingGlass.lean)
in §8.3 Exercise 4(f) has a unique stationary surface once the rim
height and the loss condition are specified. The supplied examples
give different surfaces with identical printed data.
The [tea-leaf model](Zorich/MathematicalAnalysis1/Chapter08/TeaLeaves.lean)
in part (h) uses explicit drag and bottom-layer hypotheses. The
ideal flow alone admits a tracer at fixed height and radius.
In §8.7 Example 8 the rank-one map (x,y) ↦ (x,y²) at zero rules out
the printed source dimension. The [corrected surface proof](Zorich/MathematicalAnalysis1/Chapter08/Surfaces.lean)
uses k parameters and checks both inclusions in the coordinate slice.
In [§8.7 Exercise 1(c)](Zorich/MathematicalAnalysis1/Chapter08/Charts.lean)
(`exercise_8_7_1_c_charts`), the surface chart and the local inverse
theorem give smooth changes of parameters in both directions.
The [polar Jacobian](Zorich/MathematicalAnalysis1/Chapter08/Inverse.lean)
now follows by induction in `p522_l11`; `exercise_8_6_1` reuses that proof.
For `exercise_8_7_2_b_maximal`, the polar Jacobian gives smooth local
inverses and recursive angle recovery rules out any larger open chart.
The [great-circle distance proof](Zorich/MathematicalAnalysis1/Chapter08/Charts.lean)
in `p559_l45` compares arbitrary continuous paths with a meridian arc.
For [the distance Hessian](Zorich/MathematicalAnalysis1/Chapter08/Normals.lean)
in `exercise_8_7_5_b_hessian`, a symmetric operator on the tangent space
gives at most k exceptional points on a normal line.
The [one-dimensional Morse proof](Zorich/MathematicalAnalysis1/Chapter08/Morse.lean)
in `exercise_8_6_6_a` uses a quotient limit. The separate proof of
Hadamard’s lemma (`p532_l59`) differentiates radial averages at finite
orders. The division proof in `exercise_8_6_2_b` applies the same argument
in a transverse coordinate and glues the resulting local quotients.
For Morse’s lemma (`p533_l62`), two radial averages give the symmetric
coefficients. Successive square completions preserve the other rows
at the critical point. The inverse theorem supplies the local C¹ chart.
The [Sylvester criterion proof](Zorich/MathematicalAnalysis1/Chapter08/Extrema.lean)
in `remark_8_4_2` uses successive Schur complements for the leading
minors and coordinate restrictions for arbitrary principal minors.

The remaining readings in §§5.2–5.3 have linked obstructions or corrections.
[Newton's laws](Zorich/MathematicalAnalysis1/Chapter05/GravitationalEnergy.lean)
give conservation of energy for any finite number of bodies. The
[binomial proof](Zorich/MathematicalAnalysis1/Chapter05/Taylor.lean)
uses the Cauchy remainder. The
[smooth interpolation construction](Zorich/MathematicalAnalysis1/Chapter05/PrescribedDerivatives.lean)
also supplies a series with zero radius of convergence.
The [Hölder proof](Zorich/MathematicalAnalysis1/Chapter05/Extrema.lean)
in `p260_l37` normalizes the two power vectors and recovers equality
from the individual Young comparisons, with zero vectors treated separately.
Minkowski’s inequalities (`p261_l18`) apply that comparison twice on the
support of the sum and characterize equality by proportionality.
The trigonometric substitutions (`p346_l54`) preserve the reduced
denominator’s domain under reflection and include both Jacobians.
For [unicursal curves](Zorich/MathematicalAnalysis1/Chapter05/ReductionProblems.lean),
`p347_l19` now combines the rational Jacobian with a common denominator
for every monomial of the two-variable numerator and denominator.
For [Exercise 5.7.4(b)](Zorich/MathematicalAnalysis1/Chapter05/BinomialDifferentials.lean),
all three sufficient conditions now yield elementary primitives
on the positive real branch. The necessity remark fails for b = 0.
In [Exercise 5.7.5(c)](Zorich/MathematicalAnalysis1/Chapter05/QuarticReduction.lean),
x⁴+x rules out every chart with the printed denominator square.
The fourth-power correction covers every quartic after separating
a repeated real factor when necessary.
[Exercise 5.7.5(d)](Zorich/MathematicalAnalysis1/Chapter05/QuarticRadical.lean)
constructs the normalized radical and transforms any polynomial
quotient on each sign branch with precisely the original pole
restrictions.
The radical decomposition (`p348_l23`) constructs three reduced rational
coefficients by grouping powers of the radical and then of x.
[Exercise 5.7.5(i)](Zorich/MathematicalAnalysis1/Chapter05/EllipticReduction.lean)
integrates the rational and odd terms explicitly and bounds the
extra exceptions from conjugation by a finite set.
For [Exercise 5.7.5(j)](Zorich/MathematicalAnalysis1/Chapter05/EllipticCharts.lean),
the two real substitutions cover the positive radicand domain and
preserve the pole restrictions. The printed √m₁ still fails for
negative m₁.
The exceptional elliptic recurrence (`p348_l66`) cancels one factor
before lowering the pole order at 0, 1 and 1/k².
[Exercise 5.7.5(l)](Zorich/MathematicalAnalysis1/Chapter05/EllipticIntegrals.lean)
assembles the full quartic reduction for finite combinations of the
three Legendre kinds. It permits complex third-kind parameters to
handle conjugate poles. The single-form reading remains open.
The [general cubic reduction](Zorich/MathematicalAnalysis1/Chapter05/CubicIntegrals.lean)
in `p344_l107` uses both sides of a real root to reach the quartic
result with the Jacobian and denominator restrictions preserved.
The [elliptic inverse proof](Zorich/MathematicalAnalysis1/Chapter05/EllipticInverses.lean)
for `p345_l51` gives an analytic primitive near each regular value
and a doubly periodic meromorphic continuation of its inverse.
The cubic primitive (`p348_l89`) uses the increasing tangent chart to
give a single first-kind formula on x > −1.
The two trigonometric primitives (`p348_l94`) include the reflected
components, the limiting logarithm and the empty-domain case.

### Work through the remaining records

| Scope | Records | What to do |
|---|---:|---|
| Chapter 5, §5.7 and Chapter 6 | 4 | Resolve the claims on non-elementarity. For `p390_l48` and `p403_l43`, define the class of elementary primitives and prove a differential-algebraic obstruction. A series expansion or a special elliptic parameter does not prove non-elementarity. |
| Chapters 2–3 | 5 | Address the independence of the continuum hypothesis. Prove the Gelfond–Schneider theorem and apply it to the example. One prime-counting asymptotic proof can serve `p157_l45` and `example_3_2_36`; divergence alone cannot. |

The [parallel postulate proof](Zorich/MathematicalAnalysis1/Chapter02/ParallelPostulate.lean)
for `p098_l09` supplies two models of Tarski’s other plane axioms.
The Euclidean model satisfies the parallel axiom and the Klein disk
refutes it.
The supplied [proof of Abel’s theorem](Zorich/MathematicalAnalysis1/Chapter02/GeneralEquation.lean)
for `p057_l32` identifies the full symmetric Galois group of the general
equation and rules out radical solutions in every degree above four.
The [circle construction proof](Zorich/MathematicalAnalysis1/Chapter02/Constructions.lean)
uses [Bruckner’s proof for π][pi]. Both occurrences of the transcendence
of e use the [same proof](Bruckner/ElementaryRealAnalysis/Chapter02/HermiteExponential.lean).

To reproduce these counts, select Zorich issue records with neither a
`counterexample` nor a `correction`.

## Bridger — distinguish convergence, computation and decisions

[Chapter 8 notes][bridger] · [Issue records][bridger-issues]

**Fourier convergence.** `p301_l46` (PDF 301) needs Carleson's theorem:
the ordinary symmetric Fourier partial sums of square-integrable periodic
data converge almost everywhere. Abel convergence is a different limit;
[divergence at one point][divergence] is compatible with the claim. Identify
a proof for the exact periodic setting, match the period, measure,
coefficient normalization and symmetric truncation to the book, then
deduce the continuous case. Keep it open until those steps are supplied.

**Constructive qualifications.** The other 201 records have links, but some
links give only conditional results or reductions:

- `p066_l12_constructive` and `p169_l16`: distinguish an algorithm that
  supplies a weak sign from a classical disjunction. State any required
  sign witness explicitly. Failure to find one does not prove nonmembership.
- `p176_l68_value`: retain both branches for `π + e` unless its rationality
  is established. Likewise, keep the Goldbach examples as reductions, not
  decisions. Neither reduction proves undecidability.

## Bartle and Sherbert — recover the source and check corrections

[Chapter 11 notes][bartle] · [Issue records and exclusions][bartle-issues]

All 102 open readings have a separate obstruction and correction. No
independent unfinished argument was identified. **Recover a clean third
edition** and compare these passages before revising the reconstruction:

| PDF (printed) | Defect | What to compare |
|---|---|---|
| 328 (316) | The scan resumes mid-proof. | Check the endpoint cuts in [`p328_l04` and `p328_l07`][components] against the missing transition and Exercises 19–22. |
| 344 (332) | Overprinting obscures the transition. | Check the compact-space cover criterion [`p344_l05`][metric] against the original passage, §11.2 and Hint 11.4.11. |

For ambiguous hypotheses, read adjacent parts together. For instance,
`theorem_4_2_4_b` needs the numerator limit from part (a). Keep the
standalone reading and the corrected quotient law distinct. Update the
exclusion notes only when the replacement source resolves the ambiguity.

## When to treat a result as a reference

1. Look up the ID in the book's `coverage/issues.json` and
   `coverage/manifest.json`. Compare the source span, Lean statement,
   assumptions and requested proof method. Record exactly what changed.
2. Keep a false original open. Link its witness and separately named
   correction. For a genuine proof gap, supply the original conclusion
   under the original hypotheses and update the import list and progress
   notes. Do not count a second source occurrence as a second proof.
3. All four author roots are now [default Lake targets][lake]. Check the
   [GitHub build][ci] for the revision under review, repair compilation
   failures and audit the assumptions of each comparison theorem before
   using it as a reference.

[snapshot]: https://github.com/wsollers/formalized-mathematics/commit/941714225e766dbc2ff8d550f54306cbaa37ac01
[tao]: Tao/Analysis1/PROGRESS.md
[tao-issues]: Tao/Analysis1/coverage/issues.json
[choice]: Tao/Analysis1/Chapter08/Choice.lean
[pi]: Bruckner/ElementaryRealAnalysis/Chapter02/LindemannPi.lean
[zorich]: Zorich/MathematicalAnalysis1/PROGRESS.md
[zorich-issues]: Zorich/MathematicalAnalysis1/coverage/issues.json
[zorich-manifest]: Zorich/MathematicalAnalysis1/coverage/manifest.json
[dual]: Zorich/MathematicalAnalysis1/AppendixC/Examples.lean
[coordinates]: Zorich/MathematicalAnalysis1/AppendixF/Coordinates.lean
[taylor]: Zorich/MathematicalAnalysis1/Chapter05/Taylor.lean
[rank]: Zorich/MathematicalAnalysis1/Chapter08/Rank.lean
[bridger]: Bridger/RealAnalysisConstructive/PROGRESS.md
[bridger-issues]: Bridger/RealAnalysisConstructive/coverage/issues.json
[divergence]: Bridger/RealAnalysisConstructive/Chapter08/Divergence.lean
[bartle]: Bartle/RealAnalysis/PROGRESS.md
[bartle-issues]: Bartle/RealAnalysis/coverage/issues.json
[components]: Bartle/RealAnalysis/Chapter11/Components.lean
[metric]: Bartle/RealAnalysis/Chapter11/MetricTopology.lean
[lake]: lakefile.lean
[ci]: https://github.com/wsollers/formalized-mathematics/actions/workflows/lean.yml
