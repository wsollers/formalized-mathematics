# Tasty Bits of Several Complex Variables: coverage

**Lean was not run. The drafts remain unverified.** Implemented means an
authored definition or proof script; referenced means direct reuse. The
[manifest](coverage/manifest.json) records source items, not helpers or
aliases. See [issues and exclusions](coverage/issues.json) for gaps.

| Unit | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| Chapter00 | Introduction and §0.1, PDF/printed 5–12 | 65 | 5 | 1 |
| Chapter01 | Holomorphic functions in several variables, §§1.1–1.6, PDF/printed 13–46 | 253 | 8 | 4 |
| **Total** | **66 of 371 exercise headings** | **318** | **13** | **5** |

## Chapter00

All eight pages reviewed, including the continuation of the derivative
estimates. There are three numbered theorems and no exercise headings,
subparts or solution lists in this unit. The drafts cover complex and real
coordinates, smoothness, holomorphy and Wirtinger calculus, the two maximum
principles, harmonic conjugates and the higher-dimensional contrast, the
disc formulas, uniform series bounds, coefficients, derivatives and compact
convergence.

**Open:** Theorem 0.1.1 for arbitrary positively oriented piecewise smooth
Jordan boundaries. The disc result, angular parametrization and estimates
are independent of this gap and do not require holomorphic extension across
the unit circle.

## Chapter01

All 66 exercise headings are accounted for, including the 12 lettered
parts under five headings. The 75 exercise records count those parts
individually and separately record a correction and counterexample to
Exercise 1.5.10. No extra headings are counted for those two records.

The drafts cover local boundedness and coordinate derivatives, polydisc
integrals, Taylor and Laurent expansions, compact convergence, continuation,
Jacobians and implicit functions, proper maps, automorphisms, extension,
zero sets and injectivity. The plane mapping argument uses a normal family
maximizing separation of two points. The group comparison uses square roots
of involutions, independently of the proper-map obstruction.
For the Fatou–Bieberbach example the draft linearizes a polynomial
automorphism at zero and extends the coordinates to its attracting basin.

**Open:** Two arguments remain missing: the Hartogs implication
from separate holomorphy alone (p. 14) and the global quotient theorem for
meromorphic functions on domains (p. 27). Two assertions fail in their
stated generality. The relative compactness reformulation on p. 33
needs separation hypotheses, and
Exercise 1.5.10 needs connectedness. The drafts include counterexamples
and versions for Hausdorff spaces and bounded domains, respectively.

Only source and coverage text were reviewed. **Lean was not run; all
Chapter01 proofs are unverified.**

**Next:** Chapter02, §2.1, PDF/printed page 47.
