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

See [SOURCE.md](SOURCE.md) for the edition and location convention.
