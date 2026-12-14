# Mathematical Analysis I — progress

**Paused after Chapter 4.** The source and proof-text pass covers PDF 22–191,
through printed page 170, §4.2.3 Exercise 15. The pass includes examples,
mathematical figures, proof constructions, exercises, hints and continuations.

| Coverage | PDF | Implemented | Referenced | Open | Total |
|---|---|---:|---:|---:|---:|
| §1.1 Logic | 22–26 | 16 | 2 | 0 | 18 |
| §1.2 Sets | 26–33 | 59 | 4 | 3 | 66 |
| §1.3 Mappings | 33–46 | 115 | 18 | 6 | 139 |
| §1.4 Supplementary material | 46–55 | 82 | 1 | 7 | 90 |
| Chapter 1 | 22–55 | 272 | 25 | 16 | 313 |
| §2.1 Axioms and properties | 56–67 | 42 | 10 | 4 | 56 |
| §2.2 Number classes and computations | 67–91 | 188 | 5 | 23 | 216 |
| §2.3 Completeness lemmas | 91–95 | 26 | 2 | 4 | 32 |
| §2.4 Countable and uncountable sets | 95–99 | 45 | 1 | 7 | 53 |
| Chapter 2 | 56–99 | 301 | 18 | 38 | 357 |
| §3.1 Limit of a sequence | 100–127 | 152 | 8 | 13 | 173 |
| §3.2 Limit of a function | 127–169 | 218 | 4 | 14 | 236 |
| Chapter 3 | 100–169 | 370 | 12 | 27 | 409 |
| §4.1 Basic definitions and examples | 170–177 | 60 | 3 | 3 | 66 |
| §4.2 Properties of continuous functions | 178–191 | 133 | 4 | 7 | 144 |
| Chapter 4 | 170–191 | 193 | 7 | 10 | 210 |
| Cumulative | 22–191 | 1,136 | 62 | 91 | 1,289 |

**Chapter 1.** Fifteen original readings have linked obstructions and corrected
statements: unrestricted comprehension, two empty-product exceptions,
the Lorentz domain, rectifiability, global energy, the argument type,
image monotonicity, deterministic flow, the mixed-pair bound in two
locations, the reversed limit, the missing zeroth layer, the empty
minimum and the scope of extensionality. The remaining gap is
`p050_l28`: independence of choice from the listed principles, not
settled by the construction of a choice set in `ZFSet`.

**Chapter 2.** Thirty original readings have linked obstructions and
corrections. They concern quantifier scope and empty sets, fraction
representatives, the square-cut calculation, calibration and signs,
error bounds, positional notation and carries, rational cuts, integer
rank budgets, interval endpoints, bisection and ternary expansions.
The other eight entries remain open:

- `p057_l32`: nonsolvability of the generic equation in each degree above four.
- `p060_l14`: an internal real-number construction from the stated set axioms.
- `p073_l15`, `p073_l16`, `p073_l19`, `p073_l34`: transcendence of π,
  Gelfond–Schneider and its example, and the geometric construction
  bridge for rectifying and squaring the circle.
- `p098_l04`, `p098_l09`: the two independence claims, respectively for
  the continuum hypothesis and the parallel postulate.

**Chapter 3.** The pass covers §3.1 Definitions 1–21, Examples 1–28 and
Exercises 1–8, and §3.2 Definitions 1–25, Examples 1–45 and Exercises
1–11, including the four figures and the base table. The 24 disputed
originals have separate witnesses and corrections. They concern strict
versus attained bounds, signs, ranks, continued fractions, exponent
rescaling, logarithmic intervals, empty families, included endpoints,
absolute versus relative error, substitutions, inconsistent sequence
letters and a zero factor in a product. Three entries concern two
unproved results:

- `p124_l55`: transcendence of Euler’s number. Irrationality is separate.
- `p157_l45` and `example_3_2_36`: the prime number theorem. Counting
  divergence and the equivalence of two formulations do not prove the
  asymptotic law.

**Chapter 4.** The pass includes §4.1 Definitions 0–7, Examples 1–12 and
Fig. 4.1; §4.2 Definition 1, Theorems 1–5, Propositions 1–4, the
intermediate-value and jump corollaries, Examples 1–11 and Exercises
1–15 with their subparts. Ten disputed readings remain open, each
with a separate obstruction and correction:

- `p173_l30`: equality of a constant image with a singleton needs a point
  in the domain.
- `p176_l08`: repairing the limit at one point does not repair other
  discontinuities as required by the whole-domain reading of Definition 5.
- `p177_l41` and `exercise_4_2_1_c`: the reduced denominator of zero is
  one. Both the real and rational restrictions have a discontinuity there;
  one-point repair is local.
- `p182_l53`: the reciprocal and logarithm examples use an omitted
  boundary, not a point of the stated domains.
- `exercise_4_2_10_a`, `_c`, `_d`: exact degree excludes zero and is not a
  closed degree bound. Existence is given for degree at most n.
- `exercise_4_2_12_d`: the polynomial must be normalized and the error
  minimized in the monic class, not over all degree-n polynomials.
- `exercise_4_2_13_b`: a singleton admits a best fit but not an alternant.
  The two directions are given for a nondegenerate interval.

See [coverage](coverage/manifest.json), [issues and exclusions](coverage/issues.json)
and [representation](REPRESENTATION.md). **Lean was not run and the proofs
remain unverified.**

**Next only if requested:** Chapter 5, PDF 192 (printed 171).
