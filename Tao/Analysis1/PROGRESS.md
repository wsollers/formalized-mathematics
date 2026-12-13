# Analysis I: coverage

**Lean was not run and the proofs remain unverified.** `Implemented` counts
written definitions and proof scripts. `Referenced` counts reused notions.
`Open` counts original claims not established as stated. Totals count
source records, not distinct problems or independent errors.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 18–29, §§1.1–1.2, including Examples 1.2.1–1.2.13 | 69 | 1 | 6 |
| 2 | PDF 30–49, §§2.1–2.3, Exercises 2.2.1–2.2.6 and 2.3.1–2.3.5 | 155 | 3 | 0 |
| 3 | PDF 50–90, §§3.1–3.6, including all exercises and additional challenges | 305 | 10 | 3 |
| **Total** | **552 source records** | **529** | **14** | **9** |

Next: Chapter 4, PDF 91 (printed 74).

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
Review covered rendered pages, source spans, names, dependencies and
proof text only. **Lean was not run and the proofs remain unverified.**
