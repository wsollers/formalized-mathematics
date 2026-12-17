# Basic Analysis I: representation

The book root `Lebl/BasicAnalysis1.lean` directly imports each module.
Names in the manifest are relative to `Lebl.BasicAnalysis1.ChapterNN`.
Numbered items use their source labels; `pNNN_lNN` denotes an unnumbered
item by PDF page and extraction line. Each readable name is a direct
`abbrev`. A multi-part record can prove a conjunction; separate named
exercise parts have separate records. Helpers are not separate book items.

## Chapter 0

- **Numbers and indexing.** `ℕ+` is the book's ℕ. In arithmetic statements
  `ℕ` has an explicit positive bound or the claim also holds at zero. Range
  sums use position `i + 1`, except for the geometric sum beginning at
  exponent zero. `oneBased n` shifts `Fin n` onto the actual segment from
  one through `n`. `Equiv.pnatEquivNat` subtracts one from a positive index.
  The finite tables on pages 15–17 use zero-based indices in source order;
  the labels a through d on page 15 have indices zero through three.
- **Sets.** The source's ordinary subset sign allows equality (`⊆`); use `⊂`
  for proper inclusion. Types model whole universes, `Set α` subsets, `↥A`
  the elements of a subset, `Aᶜ` ambient complement and `A \ B` difference.
  Elements of `Set (Set α)` may themselves be sets. Indexed intersections
  are taken in the ambient type. The empty-index issue for Exercise 26 is
  recorded separately. Figures are represented by their membership data;
  Exercise 7(a) also includes a shaded text diagram.
- **Maps.** Functions are total on their stated domains. Definition 0.3.11
  gives the graph equivalence; a range need not be the codomain. The claim
  about formulas uses any countable syntax and interpretation. The Laplace
  example uses real parameters on the domain of integrability. The integral
  functional takes a continuous map on the closed unit interval and projects
  the integration variable into it; this introductory example does not
  identify general Darboux integrals with measure integrals. Real cube
  roots use a sign split, not a fractional power of negative inputs.
- **Relations and cardinality.** Positive denominators ensure that the
  cross-product relation is the kernel of rational evaluation. The quotient
  equivalence sends each pair to its fraction. `Cardinal.mk`, embeddings
  and equivalences model size, comparison and bijections. Cardinal
  comparisons use a common universe; comparisons to `#ℕ+` use small types.
  `Set A` is the powerset of a type, `𝒫 A` that of a subset. For finite sets
  use `Set.ncard` with finiteness established. The pairing enumeration
  uses increasing sums, then increasing first coordinates, as in Figure 4.
  For rationals, `FreshRank` retains only first occurrences in that order.
  The two copies of these ranks index positive and negative fractions,
  and `none` indexes zero.

## Chapter 1

- **Order and arithmetic.** Use `LinearOrder`, `Field` and
  `IsStrictOrderedRing` together. Closure is part of the types of the
  operations. `LeastUpperBoundProperty` requires a witness only for
  nonempty sets bounded above. Theorem 1.2.1 expresses uniqueness as an
  order-preserving field isomorphism fixing the rational embedding.
  Comparing areas means pulling back a strict order along an injective
  measurement, not asserting geographic facts. The three labels in the
  field-table problem are in `ZMod 3`; `Word` uses `Fin 26` from a to z.
  In the reordered naturals, completed naturals, two chains and countable
  lists, index zero stands for the book's first element.
- **Bounds.** `IsLUB` and `IsGLB` express actual bounds; real `sSup` and
  `sInf` are used with the needed existence hypotheses. Empty and unbounded
  cases use images in `EReal`. The three predicates in `p034_l06` mark
  the specified indeterminate forms rather than adopting Mathlib's total
  arithmetic at those inputs. A real supremum of a rational set takes the
  image under the rational cast. The Dedekind-cut construction uses that
  convention. Rational powers and the cut construction are related to
  Mathlib real powers by explicit equalities; the latter bridge uses
  continuity. Bounded functions have an absolute bound on their domain.
- **Intervals and size.** The nine shapes require distinct ordered finite
  endpoints when there are two; order-connected singletons and the empty
  set are not book intervals. `BijOn` expresses a bijection on a restricted
  domain. The dyadic rearrangement assigns internal boundaries to the
  block on their left. The nested-gap argument uses the least enumeration
  index in each gap, then takes the supremum of the left endpoints.
- **Positional fractions.** `d i : Fin b` is the book's digit in position
  `i + 1`. A prefix of length zero is allowed and equals zero, so adjoining
  it does not affect the supremum. `p045_l29` identifies the truncation
  supremum with `Real.ofDigits`. `residual d n` is the value of the shifted
  stream, not the unscaled error. `regular` excludes zero residuals:
  complementing the usual floor digits of `1 - x` implements the book's
  strict lower bound. `ordinary` excludes residuals of one. Thus a
  terminating interior value has two streams, while zero and one each have
  only one with fixed integer part zero. Finite decimals use a nonnegative
  numerator and natural exponent; `p048_l34` relates this to signed integer
  data. In a period witness `N` counts skipped digits, so repetition begins
  at position `N + 1`. The square code rescales both inputs to `[1/2,1]`
  before interleaving, so neither input needs a special zero convention.

See [SOURCE.md](SOURCE.md) for the edition and location convention.
