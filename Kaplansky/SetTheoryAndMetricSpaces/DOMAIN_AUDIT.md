# Domain audit and explicit corrections

Reviewed 2026-12-10 against the local source. A resolved source issue means the
formalization contract is settled; it does not mean the corresponding theorem
has been proved. The original numbering and source locations remain intact.

## Empty metric spaces remain valid

The definition on printed 68 (PDF 82, lines 8-14) imposes four conditions on
distances and no nonemptiness condition. Example 2 on that page allows any
subspace. Nothing here justifies excluding the empty set globally. Its metric
axioms, sequential completeness, and sequential compactness hold vacuously.

Use the nonnegative extended-real convention `diam(empty) = 0`. This is an
explicit completion of the diameter convention on printed 69 (PDF 83,
lines 21-25), where the supremum of an empty family is not specified. Finite
diameter can alternatively be expressed as the existence of a finite upper
bound for all pairwise distances, including the empty case. Do not use a real
supremum without its necessary nonempty and bounded hypotheses.

## Theorems 68 and 69: attainment

Printed 99-100, PDF 113 lines 38-45 and PDF 114 lines 11-12; images checked.

- Theorem 68: every compact metric space has finite diameter. If the space is
  nonempty, two points attain that diameter. The numbered declaration should
  preserve both clauses, with nonemptiness required only for attainment.
- Theorem 69: a continuous real function on a compact metric space is bounded.
  If the domain is nonempty, there are points of global minimum and maximum.
  Again retain unconditional boundedness and conditional attainment.

Counterexample to unconditional attainment: the unique real-valued function
on the empty compact space has no argument at which to attain an extremum;
the space also has no pair of points. This is a genuine omitted hypothesis,
not an OCR error. The proof of Theorem 68 starts by choosing pairs of points.
The preceding assertion on PDF 114 lines 7-8 that a closed bounded-above real
set contains its supremum likewise requires nonemptiness.

## Theorem 76: product equivalences

Printed 107, PDF 121 lines 30-33; image checked. The product uses the maximum
metric specified on PDF 120 lines 21-25.

For **nonempty X and nonempty Y**, retain each of the five printed
equivalences: completeness, compactness, separability, precompactness, and
finite diameter of `X × Y` iff the property holds for both factors. Record
forward construction results without nonemptiness where they remain valid.
More generally, for each of these five properties P the all-domain statement is
`P(X × Y) iff X is empty or Y is empty or (P(X) and P(Y))`.

Why both factors matter: an empty factor makes the product empty, hence gives
all five properties regardless of the other factor. Examples of a failing
other factor are the open unit interval for completeness, the real line for
compactness and boundedness, an infinite uniformly discrete space for
precompactness, and an uncountable uniformly discrete space for separability.
Nonempty factors permit coordinate slices and the projection arguments.

## Theorem 77: contraction fixed point

Printed 108-109, PDF 122 lines 19-22 and 30-31, PDF 123 lines 3-9; PDF 122
image checked, continuation text checked.

Require a **nonempty** complete metric space. Preserve the printed hypothesis
that there is a real `k < 1` bounding distances by `k` times the original
distance; do not silently strengthen it to `0 <= k`. Since distances are
nonnegative, `q = max(k, 0)` also bounds the contraction and satisfies
`0 <= q < 1`. This supplies a valid constant for geometric estimates, including
the singleton case with negative k. The empty space's unique self-map satisfies
the contraction bound for k = 0 but has no fixed point. The printed proof's
choice of an initial point makes the omitted nonemptiness explicit.

## Theorem 79: second category

Printed 111-112, PDF 125 lines 42-44 and PDF 126 lines 15-26; PDF 126 image
checked and definition text checked.

Require a **nonempty** complete metric space to conclude that the entire space
is of second category in itself. The empty space is a countable union of empty
nowhere dense sets, hence is of first category under the printed definition.
The stronger open-set formulation is that every nonempty open subset of a
complete metric space is not meagre in that space. Do not confuse this with
the assertion that a space is Baire: the empty space is a Baire space, so that
property alone would not reproduce the printed second-category conclusion.

## Opening set theory

Complementation on printed 6 is relative to a specified set U, with A and B
included in U. These inclusion hypotheses must remain visible for double
complementation and union with the complement. Arbitrary intersections need
an ambient type (or set) even for an empty index family. No universal set of
all sets is introduced. Exercise 8(c,d) uses a fixed U; when the index set is
empty, its intersection must be taken inside U for the De Morgan laws to hold.

These decisions resolve the recorded metric nonemptiness issue and the opening
complement conventions. They are not a declaration that every domain issue in
the remaining book has been discovered or resolved.
