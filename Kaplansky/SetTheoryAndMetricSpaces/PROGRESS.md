# Kaplansky formalization progress

Source audit complete through Section 1.3 (PDF 28, line 36). Whole-book audit
and formalization remain incomplete. Sections are audited before their proofs,
following the user-authorized incremental workflow.

## Section 1.3

All **70 source entries** are inventoried, including 16 exercises, defining
order properties, examples, representation claims and explicit domain corrections.
**68 are verified; 2 remain inventoried but unproved.**

Verified work includes:

- The rational interval [0,2] is a chain with both endpoints but is not complete:
  its subset of members whose square is less than two has no supremum.
  The proof uses the specific constructed square-root-of-two cut and its
  irrationality, with zero included explicitly.

- The constructed real numbers form a chain, every real subset inherits that
  chain structure (including the empty subset), and the full real chain has no
  upper bound. The carrier and order come from Landau signed Dedekind cuts.
- Adjoining distinct negative and positive infinities gives a complete chain.
  Bounded real suprema follow from Dedekind partitions; arbitrary extended-real
  suprema and infima include empty subsets and unbounded subsets.
- Partial orders and their defining properties, strict and reversed comparison,
  chains, induced and powerset orders, bounds and uniqueness, endpoints,
  segments, convexity, antichains and subchains.
- Lattices, joins and meets, completeness, distributivity, complements and
  Boolean algebras; equivalence with chosen-operation representations.
- Equivalence of the two distributive laws; explicit construction of the
  powerset as a complete complemented distributive lattice.
- Every finite Boolean algebra is order-isomorphic to the full powerset of
  its finite atom set. Atom separation and finite joins prove both directions;
  the one-element algebra is included.
- The infinite finite-or-cofinite Boolean algebra is not a full powerset:
  the even-singleton family has no supremum, unlike any complete powerset.
- Bounds for nonempty finite subsets and a smallest member of a finite
  nonempty chain; the exact four-point counterexample from Figure 6.
- Every finite chain is order-isomorphic to the natural order on `Fin n`,
  proved by sorting an exhaustive duplicate-free enumeration, including n=0.
- Exactly two two-element order types: explicit isomorphisms to the chain
  or antichain, together with proof that the representatives are distinct.
- Exactly five three-element order types, matching Figure 4: antichain, one
  edge, one minimum, one maximum and chain. Exhaustion and pairwise distinction
  are kernel-checked and transported to any carrier with exactly three elements.
- Exercise **7**: sixteen four-element order types with pairwise distinction
  and exhaustion; exactly the diamond and four-element chain are lattices.
  [Hasse diagrams](Section1_3/FourOrders.svg) use the formal representative indices.
- Exercise **8**: five five-element lattice types, with complete classification
  and pairwise distinction. Explicit join/meet tables prove that exactly M3
  and N5 fail distributivity; [diagrams](Section1_3/FiveLattices.svg) show all five.
- Exercise **2**: member extrema for every nonempty subset force a finite
  chain, including the empty carrier. The proof produces an exhaustive list.
- Exercise **14**: every infinite partial order contains an infinite chain
  or antichain. An injective homogeneous sequence is constructed using nested
  infinite subsets and classical choice, with no countability hypothesis.
- Exercise **16**: a finite order of width n has a disjoint cover by n
  chains, and no smaller chain cover exists. Strong induction proves the
  upper bound and includes the empty carrier. All 16 section exercises are verified.
- Exercise **15**: finite height n gives a disjoint cover by n antichains,
  and every finite antichain cover needs at least n classes. Infinite carriers
  of finite height and the empty height-zero carrier are included.
- Exercises **3 and 4**: the usual positive-integer chain is not complete,
  adjoining infinity makes it complete (including empty subsets), and positive
  divisibility is a gcd/lcm lattice that is not complete.
- Exercises **1, 5, 6, 9, 10, 11, 12 and 13**: strict-order construction,
  powerset-chain characterization, chain distributivity, unique complements,
  completeness from suprema, conditional infima, the lower-segment criterion,
  and decomposition of convex sets into lower and upper segments.

The first coherent increment was committed as `694c448` (audit and partial
orders); `5ab8389` adds lattice constructions and further proofs. `f28ef42` proves the
order type of every finite chain; `32adc5c` classifies two-element
orders. `a03fce0` proves the five three-element order types. `869af57` settles the
positive-integer Exercises 3 and 4. `f66259c` proves Exercise 2.
`60e5bcd` proves the antichain decomposition and minimality in Exercise 15.
`4380701` classifies four-element orders in Exercise 7; `23cfa21` classifies
five-element lattices and their distributivity in Exercise 8. `333762e` proves
the infinite chain-or-antichain theorem, Exercise 14. `f2c22d6` supplies the
chain-cover lower bound and finite optima; `92b1401` supplies the decomposition
and joining lemmas. `49ccc75` completes Exercise 16 and the finite induction.
`dc56318` proves the finite Boolean-algebra powerset representation. The
infinite counterexample is committed as `652991b`. `b73fa99` proves the three
real-order examples using the constructed Landau reals. `8d12457` constructs
the extended real chain and proves its completeness. `3821bc4` proves the
bounded rational-interval counterexample. The current increment supplies
proper-filter extension, maximal-filter Boolean laws, nonempty-chain unions,
and separating principal filters for the general representation theorem.
The map to sets preserves all finite Boolean operations; injectivity and
maximal-extension existence remain unproved, so no source entry is promoted.

## Overall coverage

- **127 verified source entries, 226 helpers; 480 constants checked with aliases.**
- Manifest: 669 entries, of which 127 are verified, 27 inventoried and 515 located.
- Thirteen pages (PDF 15-27) completely audited; PDF 28 through line 36 audited.
- Numbered book theorem coverage remains **0/79**. The opening material uses
  unnumbered claims, local equation labels and exercises.
- Root README remains empty; source PDFs, extracts and renders remain outside Git.

## Remaining work

Section 1.3 still needs the general Boolean representation and the infinite
finite-width chain-decomposition extension. These two entries are tracked
explicitly and are not counted as verified. The next Boolean-representation
step is maximal-extension existence, followed by separation and injectivity. The finite Exercise 16 does not establish its infinite extension.

The earlier Section 1.1-1.2 cardinality examples, numerical exercises and Boolean
ring construction also remain unfinished. Section 1.4 and later still need
source review. DOMAIN_AUDIT.md records resolved metric and order empty-set
issues; statement resolution does not count as a proof.

## Validation

- Kaplansky target build and declaration/alias/transitive-axiom audit passed
  for all 353 source and supporting declarations (480 constants with aliases).
- All nine Kaplansky and 13 shared/Landau checker regression tests passed.
- Four-element order and five-element lattice tables and SVGs regenerate
  byte-for-byte; diagrams
  were rendered and visually checked.
- Source dependency graph has no cycles.
- No proof placeholders or custom axioms. Only standard propext, Quot.sound
  and Classical.choice occur, as explained in REPRESENTATION.md.
- Full-book acceptance must fail: 542 source entries are not verified, the
  whole-book page audit is unfinished, and prose candidates remain unclassified.
- Concurrent edits to other books are excluded from these commits and from
  the Kaplansky audit; no whole-repository verification is claimed.
