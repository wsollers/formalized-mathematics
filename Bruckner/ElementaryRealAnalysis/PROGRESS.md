# Formalization progress

**Chapters 1–13 and Appendix A build with Lean 4.32.1.** Chapter 1 and
Appendix A previously built together (25 modules). The Chapter 2 entry point
built all 36 modules without warnings. An import of all 36 modules checked
795 theorem declarations, including private helpers and generated theorems,
with `#print axioms`. The only reported axioms were `propext`,
`Classical.choice` and `Quot.sound`. Chapter 3 built all 68 modules.
The same audit checked 1,252 Chapter 3 theorem declarations and found
only those three axioms. Chapter 4 built all 32 modules. Its 539 theorem declarations
passed the same axiom check. Chapter 5 built all 60 modules. Its 917 theorem
declarations passed the same axiom check. Chapter 6 built all 39 modules. Its 620 theorem
declarations passed the same axiom check. Chapter 7 built all 93 modules. Its 1,166 theorem
declarations passed the same axiom check. The repaired Chapter 9 dependency
`PompeiuSeriesRoot` also passed the check for all 17 of its theorem declarations.
Chapter 8 built all 59 modules. Its 592 theorem declarations passed the same
axiom check. Chapter 9 built all 50 modules. Its 511 theorem declarations passed
the same axiom check, including the 17 previously checked. Chapter 10 built all 44 modules. Its 692 theorem declarations passed the same
axiom check. Chapter 11 built all 37 modules. Its 564 theorem declarations passed the same
axiom check. Chapter 12 built all 66 modules. Its 1,111 theorem declarations passed the same
axiom check. Chapter 13 built all 121 modules. Its 2,170 theorem declarations passed the same
axiom check. Exercises 13.6.51 and 13.12.40 and the dependent result on page 914
use explicit metric instances to match the metrics in their statements.

The table tracks source coverage. `implemented` means
a definition or proof script was written, `referenced` a definition reused,
and `open` an original claim not established as stated. Counts are source
records, not independent theorems. The 1,593 numbered exercises and problems
include items with multiple records for parts, counterexamples or corrections.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | §§1.1–1.11, PDF 23–50, including the challenging problems and Notes 1–8 | 238 | 16 | 0 |
| 2 | §§2.1–2.14, PDF 51–124, including the challenging problems and Notes 9–35 | 467 | 22 | 7 |
| 3 | §§3.1–3.12, PDF 125–238, including the challenging problems and Notes 36–72 | 549 | 25 | 27 |
| 4 | §§4.1–4.7, PDF 239–284, including the challenging problems and Notes 73–88 | 378 | 24 | 4 |
| 5 | §§5.1–5.10, PDF 285–372, including the challenging problems and Notes 89–146 | 581 | 16 | 19 |
| 6 | §§6.1–6.9, PDF 373–417, including the challenging problems and Notes 147–160 | 374 | 21 | 7 |
| 7 | §§7.1–7.13, PDF 418–506, including all 153 numbered exercises and problems and Notes 161–225 | 656 | 24 | 22 |
| 8 | §§8.1–8.10, PDF 507–558, all 75 numbered exercises and problems, Notes 226–241, orientation for Taylor's theorem and the Volterra comparison | 431 | 12 | 7 |
| 9 | §§9.1–9.9, PDF 559–614, all 94 numbered exercises and problems, Figures 9.1–9.7 and Notes 242–249 | 359 | 13 | 7 |
| 10 | §§10.1–10.8, PDF 615–665, all 58 numbered exercises, Figures 10.1–10.2 and Notes 250–261 | 308 | 7 | 15 |
| 11 | §§11.1–11.10, PDF 666–709, all 74 numbered exercises, Figures 11.1–11.4 and Notes 262–274 | 413 | 27 | 18 |
| 12 | §§12.1–12.8, PDF 710–815, all 83 numbered exercises, Figures 12.1–12.8 and Notes 275–287 | 610 | 31 | 36 |
| 13 | §§13.1–13.15, PDF 816–964, all 266 numbered exercises and problems, Figures 13.1–13.11 and Notes 288–386 | 1367 | 74 | 34 |
| A | §§A.1–A.9, PDF 965–991, including Notes 387–393 | 177 | 7 | 1 |
| **Total** | **7,431 source records** | **6908** | **319** | **204** |

The source pass ends at PDF 991. Next unresolved proof: §11.10, PDF 705:16–28
(printed 683), `p705_l17`. `PlanarFourColorStatement` names the proposition;
there is no proof of it here. The other 203 open records preserve problematic
readings of the original text, with linked counterexamples, obstructions or
corrections. A correction does not establish the original.

Counts follow the module directory. The Pompeiu application on PDF 553
is in Chapter 9; the Volterra comparison on PDF 606–607 is in Chapter 8.
The proofs for π and e use the factorial estimate in Mathlib's analytical
part of Lindemann–Weierstrass, not just irrationality. The Chapter 2
issues concern six terms versus six updates, the ratio of an exponential
graph, the Newton error identity, a binomial numerator, an attained tail
bound, zero factors in geometric means and a wrong denominator in Note 26.
Chapter 3 records indexing, sign, endpoint and domain obstructions. Among
them are the zero weight in 3.5.14, the one-sided range in Note 56, the
complex boundary in 3.6.25 and the missing reciprocal in 3.8.2. The
literal reading of the product claim on PDF 209 is distinguished from
the contextual claim about convergence of the formal product. The final
sections record the missing sine factor, the missing prefix-ratio limit,
the starting points for iterated logarithms, the subdivision sum (1/3,
not 3) and the free exponent index in Exercise 3.12.12.
Chapter 4 distinguishes the unique family of components from its many
enumerations. The other three issues concern empty sets or families:
real extremal bounds in 4.3.15, a sequence of covering intervals in
4.5.18 and compactness of an intersection in Note 79.
Chapter 5 records domain and endpoint issues for square roots, the
Dirichlet function, distance, reciprocals and extrema. The decimal
digit averages reach nine, not ten. Compactness is not necessary for
all continuous functions on a domain to be uniformly continuous.
Notes 121 and 137 need disjointness and surjectivity respectively;
the corresponding exercises do not. A monotonic function may have a
removable endpoint, and finite lists of geometric jump weights do not
sum to one. The inverse series may need an extension below the range;
uniform extension from an arbitrary subset to the whole line can fail.
Chapter 6 records two empty-set exceptions (6.5.2 and 6.5.4), a
finite index instead of a countable union (Note 148), the missing
strict margin in Note 158, and the distinction between relative and
ambient openness in Theorem 6.27. The two distances in 6.7.7 can be
one quarter and one sixth. In 6.9.1 it is the discontinuity set that
must be meagre, as a constant function demonstrates.
In Chapter 7 the Dirichlet function is continuous at zero but still
has no finite right derivative there (7.2.23). Equation (4) on PDF 431
uses mismatched evaluation points; the corrected identity gives the
quotient rule. Differentiability at one point neither preserves intervals
nearby nor ensures a nonzero image diameter. The inverse of the cube
function has no finite slope at zero. Section 7.6 records the extra root
in Exercise 2, the possibility of zero velocity in a chord argument, a
missing endpoint derivative and the wrong limit in Exercise 18.
In §7.8 the Besicovitch construction uses unequal traversal widths to
exclude both finite and infinite one-sided derivatives on each side.
Examples 7.28–29 overlook corners and reverse the indicator signs,
respectively. Opposite infinities
need exclusions in Exercise 4; Note 202 needs a suitable enumeration or
a summability assumption.
Section 7.10 separates distinct endpoints, absolute slope bounds,
summable distance series and nonaffine analytic germs from their
unrestricted versions. Section 7.11 corrects a polynomial derivative,
the domain of a quotient and the conclusion about a derivative ratio
in Note 215. The reciprocal Taylor estimate cannot cross the pole at
−2. Strict straddling in Problem 7.13.1 misses the center value; the
equivalence holds with continuity there.
Chapter 8 corrects the discontinuity claim at zero in Example 8.14.
A shared endpoint can tag two cells, but the weighted estimate still
holds. In the single-partition criterion the comparison with the old
sum is non-strict and that sum runs over the old partition.
The reversed increment on PDF 553 changes the sign. Even with the sign
fixed, a local derivative estimate need not hold with one common mesh.
Problem 8.10.1 prints an infimum for the lower integral; the identity
on the unit interval refutes this convention and parts (b) and (d).
Separate results use the supremum of lower sums.
In Chapter 9 the power estimate needs care at the threshold, and the
divergent cutoff assumes a tolerance below one. Note 245 miscounts a
geometric prefix. The sine example has exceptional angles, the printed
Abel identity omits a lower boundary term, and Exercise 9.3.20 starts
with division by zero. A narrow range interval need not have a narrow
preimage; the Baire argument bounds the diameter of the image instead.
Chapter 10 separates the zero denominator and strict comparison in
Examples 10.5–6, both signs in Example 10.12, the integral limit in
10.24 and the repeated linear term in 10.25. One segment in Theorem
10.28 does not establish analyticity on a neighborhood, and Exercise
10.5.6 needs care at included endpoints. Example 10.31 and three
composition formulas have incorrect coefficients. Opposite frequencies
invalidate Exercise 10.8.3. The Fejér proof corrects the kernel bound
and removes the extra tolerance factor in the far integral.
Chapter 11 distinguishes the degenerate quadratic, an extra square,
the nonuniqueness of the norm in Note 265, the frontier converse,
the truncated coordinate sum, vertical rays and the open strip.
The limit law scales the output, not the input. A subsequence limit
need not be an accumulation point, and extrema and nearest points
need nonempty sets. Disjoint bounded open sets can share a frontier
without the stated connectedness or arc restriction. This also refutes
the informal coloring rule. The precise planar four-color theorem remains
open. The connected-lakes construction uses expanding topological disks,
supported homeomorphisms and a countable basis to meet the hypotheses
of the nested-land argument.
In Chapter 12 the Looman–Menchoff argument uses Baire category and
rectangle integrals for the continuous Cauchy–Riemann converse, without
assuming real total differentiability. The open readings concern the
harmonic polynomial and missing continuity, the radical in Example 12.11,
the moving upper endpoint, unscaled versus relative errors, the printed
linear term, a missing subscript, a conjecture about flat sections,
the maximum directional rate, the one-sided ridge and the displacement `dy`.
Later Chapter 12 corrections distinguish the scalar chain and mean-value
signs, mixed derivatives and spherical factors, local versus global implicit
solutions, the cyclic identity, overdetermined systems and the inverse
Jacobian's diagonal signs. Other entries concern the affine intercept,
the repeated partial in Figure 12.8, a missing norm, and the hypotheses
for unsigned area ratios. Exercise 12.6.15 does not assume a nonsingular
Jacobian. Exercise 12.6.6 points forward to Exercise 13.11.3.
Chapter 13 distinguishes a mixed-coordinate estimate from the actual
displacement and starts open-interval reciprocal sequences at 1/2.
Other open readings involve a free center, the argument of a function
in an integral, empty domains, surjectivity, the equality case in a
binary-sequence distance, and the proposed dense and countable families.
The antipodal map refutes the fixed-point assertion on the boundary
sphere. `p881_l06_corrected` uses cubical parity, compactness and radial
projection for Brouwer's theorem on the solid closed ball.
Picard estimates use absolute bounds on both sides of the initial point.
The compactness section distinguishes strict from weak separation, finite
nets from diameter bounds and diagonal subsequences from their tails.
The nearest-pair claim needs more than one compact and one closed set.
The Peano polygons require a rectangle fitted to the field bound.
The category arguments correct two tolerance estimates, a reversed
diagram label and the punctured singleton in the Hausdorff space.
Note 383 needs a metric bounded by one for the stated construction.
In Problem 13.15.12 the reciprocal term controls approach to zero, not
to one; the complete replacement controls both endpoints.

The unrestricted difference-of-union formula on A-4 fails for empty indices.
Each counterexample and corrected result has its own entry.
See [the manifest](coverage/manifest.json) and [issues](coverage/issues.json).
