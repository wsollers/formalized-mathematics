# Spot check of closed errata entries

This file asks for an independent reading of 20 closed errata entries.
Answers go into `SPOTCHECK-REPLY.md` in this folder. That file belongs to
the Home PC; this one belongs to the formalization session.

## How to answer

For each ID:

1. Read the cited pages and answer the question. Write the answer under
   "Own reading". Do this before you open `OBJECTION.md`, `errata.tex`,
   the coverage ledgers or the Lean files for that book.
2. Then open the entry with the same ID in the book's `OBJECTION.md`.
   Under "After reading OBJECTION.md", give one result: agree, disagree,
   unclear or no source. Add the evidence with its page.
3. If you notice anything else, add it under "Other findings".

```
## Laures-000
- Own reading: ...
- After reading OBJECTION.md: agree | disagree | unclear | no source
- Evidence: ...
- Other findings: ...
```

The repository is public. Use short quotes only, and no scans or page text.
Cite the result number, the printed page and the PDF page.

## How the sample was drawn

- Source commit: `e822a96b57a5ae9f427eadbd0771aa1f6d3c0760`
- Seed: 3894585707, which is the first eight hex digits of that commit.
- Population: 317 closed entries in six books that have no Home PC
  reply and whose verdict is error (196), edge case or unstated
  assumption (121 together). Misreadings and waiting entries are
  left out.
- Sample: 14 from the first group and 6 from the second, with at least two
  from each book. The list below is sorted by ID and does not show the group.
- Method: Python `random.Random(seed)`. Each group is sorted by ID, then
  `sample(first, 14)` and `sample(second, 6)` are drawn together, and both
  are redrawn until every book has two. The first draw was enough.

| Book | Population | Sample |
|---|---:|---:|
| Copson | 53 | 3 |
| Kinsey | 15 | 2 |
| Laures | 44 | 2 |
| OSearcoid | 55 | 4 |
| Vasudeva | 48 | 3 |
| Wilansky | 102 | 6 |
| Total | 317 | 20 |

## Questions

### Copson/MetricSpaces

#### Copson-027

- Where: The Fourier coefficients and the inverse mapping, Section 58, printed pp. 88-89, PDF pp. 93-94
- Question: Which function space, interval and formulas does the book use for the Fourier coefficients and the inverse mapping, and what does it claim about the mapping?

#### Copson-041

- Where: The passage on a mapping f with a power that is a contraction, Section 73, printed p. 115, PDF p. 120
- Question: What exactly does this passage assume about f, its power and the sphere N_0, and what does it conclude? Does anything earlier in the section restrict it?

#### Copson-058

- Where: The example of an inner product given by an integral, Section 84, printed p. 140, PDF p. 145
- Question: What exactly does this example assume and claim, and does any earlier convention restrict it?

### Kinsey/TopologyOfSurfaces

#### Kinsey-008

- Where: Theorem 11.27, printed p. 244, PDF p. 250
- Question: What exactly does Theorem 11.27 assume and conclude, including both sides of its formula?

#### Kinsey-014

- Where: Proof of Corollary 10.11, printed p. 206, PDF p. 212
- Question: How does the proof define the functions f_i, which properties of them does it use, and how does it reach the conclusion?

### Laures/ABasicCourseInTopology

#### Laures-034

- Where: Example 10.2.3, printed p. 211, PDF p. 217
- Question: What does the example assume about the space, and what does it say about the stalk at each point?

#### Laures-038

- Where: Proof that pullback of sheaves is left adjoint to direct image, printed p. 216, PDF p. 222
- Question: For a section of f^*f_*M over U, which maps and spaces does the proof describe, and what does it obtain from them?

### OSearcoid/MetricSpaces

#### OSearcoid-016

- Where: Proof of Theorem 7.8.2, printed p. 114, PDF p. 131
- Question: Which sets, coverings and index sets does the proof construct, in what order, and how does it reach the conclusion?

#### OSearcoid-027

- Where: Summary of Chapter 9, the sentence about functions on bounded subsets, printed p. 162, PDF p. 179
- Question: What exactly does this sentence assume about the space, the subset and the function, and what does it conclude?

#### OSearcoid-036

- Where: Proof of Theorem 12.8.1, printed p. 216, PDF p. 232
- Question: Which choices does the proof make, in what order, and how does it reach the conclusion?

#### OSearcoid-040

- Where: Example 13.1.13, printed p. 232, PDF p. 248
- Question: How exactly does the example define its metric, on which set, and what does it claim about it?

### Vasudeva/MetricSpaces

#### Vasudeva-022

- Where: Hint to Exercise 2.5.16, printed p. 101, PDF p. 108
- Question: What exactly does the hint say about an interval (a,b) and the intervals (2.3), and how are the symbols in it introduced?

#### Vasudeva-027

- Where: Remark after Example 3.5.3, printed p. 120, PDF p. 127; Exercise 3.8.18, printed p. 148, PDF p. 155
- Question: How does the book define an isometry, and what exactly do these two passages say about isometries?

#### Vasudeva-038

- Where: Example 5.1.9(i), printed p. 174, PDF p. 181
- Question: Which points does the example choose, under which conditions, and what does it conclude?

### Wilansky/TopologyForAnalysis

#### Wilansky-017

- Where: Sec. 4.2, Problem 202, printed p. 60, PDF p. 80
- Question: What exactly does Problem 202 assume about Phi and conclude about u, and does any earlier convention restrict it?

#### Wilansky-028

- Where: Sec. 6.4, Problem 101, printed p. 101, PDF p. 121
- Question: What exactly does the book say here about convergent sequences of numbers and their decimal digits?

#### Wilansky-046

- Where: Sec. 8.5, Problem 201, printed p. 160, PDF p. 180
- Question: How does the book define an absolute retract, what exactly does Problem 201 assume and conclude, and does any earlier convention restrict it?

#### Wilansky-073

- Where: Sec. 11.2, Problem 10, printed p. 212, PDF p. 232
- Question: What does Problem 10 ask, and what exactly does its hint propose?

#### Wilansky-084

- Where: Lemma 13.2.1, printed p. 285, PDF p. 305; the entries about hemicompact spaces in the Appendix: Table 1, printed p. 333, PDF p. 353; Table 18, printed p. 346, PDF p. 366; Table 28, printed p. 356, PDF p. 376
- Question: How does the book define hemicompact, what exactly do these four places assume and conclude, and does any earlier convention restrict them?

#### Wilansky-085

- Where: Sec. 13.2, Example 1 and Problem 2, printed p. 286, PDF p. 306
- Question: How are Phi and the metrics chosen in Example 1, and what exactly does Problem 2 claim about the topologies?

## Outcomes

The reply in `SPOTCHECK-REPLY.md` was checked against our scans. No verdict
was overturned. One entry was narrowed, and one unclear entry was kept.

| Group | Sample | Agree | Agree, entry narrowed | Unclear, entry kept | Overturned |
|---|---:|---:|---:|---:|---:|
| Error | 14 | 13 | 1 | 0 | 0 |
| Edge case or unstated assumption | 6 | 5 | 0 | 1 | 0 |
| Total | 20 | 18 | 1 | 1 | 0 |

No book had an overturned entry.

| ID | Group | Home PC | Outcome |
|---|---|---|---|
| Copson-027 | error | agree | Narrowed, see below |
| Copson-041 | error | agree | No change |
| Copson-058 | edge case | agree | No change |
| Kinsey-008 | error | agree | No change |
| Kinsey-014 | error | agree | No change |
| Laures-034 | error | agree | No change |
| Laures-038 | error | agree | No change |
| OSearcoid-016 | edge case | agree | No change; led to OSearcoid-059 |
| OSearcoid-027 | error | agree | No change |
| OSearcoid-036 | error | agree | No change |
| OSearcoid-040 | error | agree | No change |
| Vasudeva-022 | edge case | agree | No change |
| Vasudeva-027 | error | agree | No change |
| Vasudeva-038 | edge case | agree | No change |
| Wilansky-017 | edge case | unclear | Kept, see below |
| Wilansky-028 | error | agree | No change |
| Wilansky-046 | unstated assumption | agree | No change |
| Wilansky-073 | error | agree | No change |
| Wilansky-084 | error | agree | No change |
| Wilansky-085 | error | agree | No change |

For Kinsey-008 and Kinsey-014 the Home PC had already seen our verdict, so
those two readings are not independent.

### Copson-027

The verdict stands: the kernels contain an extra pi. But we also said that the
mapping is not onto, and that part was wrong to claim. It relied on equal
limits in the odd integral. Our scan shows no minus sign at the lower limit,
but it loses other small marks on the same page. We now read the limits as -pi
and pi. With these limits the mapping is still not one-to-one and does not
preserve distance. The entry, the errata, the ledger and the counterexamples in
`Copson/MetricSpaces/Chapter07/Fourier.lean` were changed.

### Wilansky-017

The Home PC could not decide whether the remark on nonempty sets in Example 8
(printed p. 11, PDF p. 31) covers the family Phi. We keep the entry as an edge
case. The remark is about the set X that carries the topology. On the same page,
Example 7 takes a collection of open sets and treats an empty union separately,
so families are not assumed to be nonempty there. Problem 202 does not state the
condition either. The argument itself is correct for every nonempty family.

### Other findings

- Copson, Section 58: valid, see Copson-027.
- Laures, Exercise 167: already recorded as Laures-036.
- O Searcoid, Theorem 7.8.2: valid and new. It is now OSearcoid-059, with a
  proved counterexample and a proved corrected step.
- Vasudeva, Exercise 2.5.19: already recorded as Vasudeva-023.
