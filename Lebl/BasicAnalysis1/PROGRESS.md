# Basic Analysis I: coverage

**Lean was not run. All proof drafts remain unverified.** Implemented
counts authored definitions and complete proof scripts, referenced counts
directly reused notions, and open counts source statements not established
as stated. Counts are source records, not distinct exercises.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 0 | Introduction, §§0.1–0.3, PDF/printed 5–22 | 131 | 16 | 1 |
| 1 | Real Numbers, §§1.1–1.5, PDF/printed 23–50 | 218 | 6 | 1 |
| 2 | Sequences and series, §§2.1–2.6, PDF/printed 51–112 | 333 | 6 | 5 |
| **Total** | **186 of 539 exercise headings** | **682** | **28** | **7** |

Chapter 0 covers the 34 labeled results, definitions and examples
0.3.1–0.3.34, all exercises 0.3.1–0.3.27 with subparts and the hint to
Exercise 5, and mathematical claims outside numbered items. The rendered
pages were reviewed through the blank page 22.

Exercise 0.3.26: the first identity fails for an empty index type if the
minuend is smaller than the ambient universe. The draft includes a
counterexample, the nonempty-index result and the unrestricted second
identity. See [issues](coverage/issues.json) and the [manifest](coverage/manifest.json).

Chapter 1 covers all 59 exercise headings (14, 17, 9, 10, 9 by section),
including subparts, the optional decimal section, and mathematical material
in prose, figures, hints and footnotes. Both Cantor arguments, the dyadic
bijections, the order characterization of the reals and the digit arguments
are uncompiled proof drafts. Page 50 has only a running header and number.

Page 34, lines 13–15: the assertion about *all* finite sets omits the
nonemptiness assumption in the cited exercise. The empty set refutes
attainment; the corrected claim is included separately.

Chapter 2 covers 85 numbered results, examples, remarks and definitions,
all 100 exercise headings (23, 16, 20, 9, 17, 15 by section) in 147
exercise records, and unnumbered claims, hints and corrections. The drafts
include the nested-interval and peak constructions, the Cauchy criterion,
ordered series and conditional rearrangements, Mertens multiplication,
power series including endpoint examples, Cesàro sums and double sums.

Five source readings remain open, with separate refutations and corrections:
ratios can approach their limit from below (p. 69); tail extrema can be
subsequences (p. 75); Exercise 2.5.13(b) cannot have a nonzero term
limit when the even partial sums converge; and both quotient arguments
on pp. 106–107 require a nonzero argument. The power series themselves
still converge at zero. See the [issue register](coverage/issues.json).

**Next:** Chapter 3, Continuous functions, PDF/printed page 113.
