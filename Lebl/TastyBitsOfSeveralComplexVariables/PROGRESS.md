# Tasty Bits of Several Complex Variables: coverage

**Lean was not run. The drafts remain unverified.** Implemented means an
authored definition or proof script; referenced means direct reuse. The
[manifest](coverage/manifest.json) records source items, not helpers or
aliases. See [issues and exclusions](coverage/issues.json) for gaps.

| Unit | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| Chapter00 | Introduction and §0.1, PDF/printed 5–12 | 65 | 5 | 1 |
| Chapter01 | Holomorphic functions in several variables, §§1.1–1.6, PDF/printed 13–46 | 253 | 8 | 4 |
| Chapter02 | Convexity and pseudoconvexity, §§2.1–2.6, PDF/printed 47–103 | 239 | 13 | 122 |
| Chapter03 | CR functions, §§3.1–3.4, PDF/printed 104–129 | 145 | 5 | 31 |
| **Total** | **230 of 371 exercise headings** | **702** | **31** | **158** |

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

## Chapter02

The 374 records cover all 122 exercise headings, including 32 lettered
parts under 13 headings. The 154 exercise records also distinguish separate
claims, corrections and counterexamples. Of those records 95 have proof
drafts, one reuses the corresponding proposition and 58 are open.

The drafts distinguish continuation on a common patch from extension on
the entire original set. They include Hartogs figures and the triangle,
tangent spaces and curvature under changes of defining equation, harmonic
comparison, holomorphic pullback, disc deformation and the four Hartogs
criteria. The Cartan–Thullen argument uses directional Taylor estimates
on a Euclidean ball instead of the rotated-box construction. For complete
Reinhardt domains the drafts relate logarithmic convexity, a single power
series, domains of holomorphy and Hartogs pseudoconvexity.

**Open:** The general compact-hole extension argument, hypersurface normal
forms, Levi invariance under nonlinear coordinate changes, the disc
Dirichlet and submean criteria, smoothing, Radó's planar theorem and the
rotated-box proof steps remain incomplete. The smooth-boundary Levi–Hartogs
equivalence and the implication from a Hartogs exhaustion to holomorphic
convexity remain open. The ledger also retains problematic assertions, including missing
nontriviality and dimension hypotheses in Exercises 2.1.5, 2.3.24, 2.5.3
and 2.5.11, separately from their counterexamples.

Only text and source renders were reviewed. **Lean was not run; all
Chapter02 proofs are unverified.**

## Chapter03

The 181 records cover 42 exercise headings (10, 13, 10 and 9 by section),
including both parts of 3.2.9, 3.2.11 and 3.4.6. The 65 exercise records
include separate implications, constructions and counterexamples: 52
proof drafts, two direct references and 11 open records.

The drafts develop complexification on real and conjugate slices, analytic
regular levels, intrinsic CR derivatives, local and global Severi extension
and uniqueness from a boundary patch. Separate arguments cover flat
traces, a smooth nonextendible sphere trace, matrix Gaussian integrals,
uniform limits on moving slices, uniform decay on parameter cylinders,
extension by filling discs and continuous removability across a smooth
hypersurface.

**Open:** The general unitary graph normalization and explicit tangent
frame are incomplete. Baouendi–Trèves still needs the chart and Stokes
comparison for a fixed patch independent of the trace. The Lewy transfers
for approximable data do not prove one- or two-sided extension for every
smooth CR function. The strongly convex filling, arbitrary compact saddle
approximation and related existence questions remain open. No unresolved
Chapter02 extension or normal-form claim is used as a theorem.

The ledger distinguishes local from arbitrary fixed neighborhoods in
3.2.2, missing connectedness in 3.2.4 and 3.2.11(a), the centering
condition in 3.2.9(a), and global versus germ nonconstancy in 3.4.4.
For 3.4.8 the proposed converse fails: the circle tests miss non-CR
functions that are constant on each Hopf orbit.

Only source, renders and coverage text were reviewed. **Lean was not run;
all Chapter03 proofs are unverified.**

**Next:** Chapter04, the ∂̄ problem, PDF/printed page 130.
