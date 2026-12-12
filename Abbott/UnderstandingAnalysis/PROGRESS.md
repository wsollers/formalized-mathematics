# Stephen Abbott: Understanding Analysis

Source: second edition (2015), corrected second printing (2016), SRC-000367.
Active request: complete the formalization through the end of Chapter 2.
That request is still in progress; Chapter 2 has not yet been formalized.

Sections 1.1-1.4 are complete, including every exercise subpart: 254 verified
source items and 19 supporting declarations. Source audits are complete for
PDF pages 14-37 (printed pages 1-24).

| Chapter | Verified items | Pending text blocks | Complete page audits |
|---|---:|---:|---:|
| 1 | 254 | 224 | 24 |
| 2 | 0 | 679 | 0 |
| 3 | 0 | 250 | 0 |
| 4 | 0 | 276 | 0 |
| 5 | 0 | 277 | 0 |
| 6 | 0 | 579 | 0 |
| 7 | 0 | 521 | 0 |
| 8 | 0 | 691 | 0 |

The full repository build passes, the declaration/alias axiom audit verifies
273 declarations, and all 19 checker regression tests pass. Full-book acceptance
still rejects pending material. The 3,497 remaining text blocks are review units,
not a count of mathematical statements.

This checkpoint adds the rational square-cut counterexample to completeness,
all supremum/infimum exercises, cut-property equivalence, nested intervals,
Archimedean properties, rational and irrational density, root existence, and
all section 1.4 exercises. Negative scaling requires a lower bound; the
square-root perturbation's strict estimate requires n > 1. Both distinctions
are recorded with proofs and source-review notes.

Next: section 1.5, Cardinality, starting on printed page 25 (PDF 38), then
sections 1.6-1.7 and all of Chapter 2. Continue in book order. Abbott's countable
sets are countably infinite; do not silently substitute Mathlib's at-most-countable
convention. Images of PDF 38-42 have been inspected but are not yet inventoried.
