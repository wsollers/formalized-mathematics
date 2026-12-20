# Topology of Surfaces — progress

Lean was not run. All scripts are **unverified drafts**. `implemented`
counts original declarations with complete scripts; `referenced` counts
direct Mathlib notions. Counts include separately identified corrections
and counterexamples, not aliases or internal lemmas.

| Unit | PDF | Implemented | Referenced | Open | Total | Exercises |
|---|---:|---:|---:|---:|---:|---|
| Chapter01, §1.1 | 7–12 | 44 | 2 | 3 | 49 | 1/1 drafted |
| Chapter02, §§2.1–2.6 | 13–41 | 187 | 11 | 2 | 200 | 34/34 drafted |
| Chapter03, §§3.1–3.5 | 42–60 | 158 | 8 | 5 | 171 | 34/36 as printed, 2 repaired |
| Cumulative | 7–60 | 389 | 21 | 10 | 420 | 69/71 as printed, 2 repaired |

Exercise 1.1 covers all 26 capitals and 10 digits in one pairwise
classification. The stroke conventions are in `REPRESENTATION.md`.

The literal exclusion of equal lengths for similar figures fails at scale
one; both the counterexample and the precise scale qualification are drafted.
Two application previews lack proofs: seven-colorability for maps on a torus
and simultaneous bisection of three possibly disconnected masses in three-space.
The full item and issue lists are in `coverage/`.

Chapter 2 has 62 exercise records for Exercises 2.1–2.34, including the
nine cases each of 2.1 and 2.3, the example requests, and all labeled parts.
Exercise 2.27 uses sequence clusters, not Heine–Borel. Two unqualified
claims remain open as printed, with separate counterexamples and repairs:
normalization does not give a unit vector at zero, and an arbitrary selection
of parallel bisectors need not produce a continuous odd imbalance. The
radial homeomorphism and Theorem 2.36 each have independent draft proofs
that avoid the respective obstruction. **Lean was not run.**

Chapter 3 has 46 exercise records covering all 36 numbered exercises,
including both projections, all three product separation cases and each of
the four spaces in both 3.33 and 3.34. Of these records 44 have draft
proofs as stated. Exercises 3.6 and 3.11 have separate refutations and
repairs: use strict rectangle bounds and require the subset itself to be
nonempty, respectively. Three further statements remain open as printed:
the integer-indexed reciprocal cover, boundedness of the ambient sequence
space and infinite overlap without excluding empty opens. Each has a
counterexample and a corrected statement. **Lean was not run.**

Next: Chapter04, PDF 61–95 (printed 55–89).
