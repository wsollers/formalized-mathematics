# Representation

Mícheál Ó Searcóid, *Metric Spaces* (2007). Modules use
`OSearcoid.MetricSpaces.ChapterNN`. Source identifiers and direct
PascalCase abbreviations are paired in the manifest. Helpers do not add
coverage. These are uncompiled drafts.

## Chapter 1

- `IsMetric d` packages the explicit laws on a curried real function so
  several metrics can coexist on one type. `metricDist` and
  `definition_1_1_1.toSpace` connect it to Mathlib `MetricSpace`. No
  inhabitant is assumed unless needed. A subset is its subtype; its
  complement is the other summand in the two-anchor extension.
- `Euclidean n` is `EuclideanSpace ℝ (Fin n)`. For competing metrics use
  the raw coordinates `Fin n → ℝ`; their instance distance is the maximum,
  **not** the Euclidean distance. Coordinate 0 corresponds to printed 1.
  `sumDistance` and `squareDistance` also handle dependent products.
  The proof of Q 1.4 inducts over the finite coordinate set. Circles
  and spheres for arc length are in center-relative coordinates, with
  minor arc length defined as radius times the angle in `[0, π]`.
- Counting numbers are `ℕ+`, with `Option.none` for the additional
  infinity point. Polynomial exponents are `ℕ` including zero;
  `Polynomial.funext` justifies using polynomials for polynomial functions.
  The rational prime norm is cast into `ℝ` and uses the matching
  absolute value on scalars. Its incompatibility with the ordinary
  rational scalar norm is recorded separately.
- `uniformGap` uses a real indexed supremum with a separate boundedness
  proof for each pair. This does not require bounded point functions.
  `Pointlike` states nonnegativity explicitly; a zero or a specified
  center supplies nonemptiness. `Isometry` need not be onto; `≃ᵢ`
  represents an onto isometry.
- `IsNorm` tests an explicit length against a specified normed scalar
  field. The basis construction takes the maximum of the coefficient
  sizes together with zero. This preserves the maximum for a nonempty
  basis and gives zero in dimension zero. A choice of basis supplies
  the separate unrestricted existence result.
- For Q 1.7 a missing letter counts as a mismatch; the recursion works
  for any alphabet with decidable equality. For Q 1.13 continuous maps
  have domain `[0,1]`; projecting onto the interval only supplies a total
  integrand to `intervalIntegral`. The endpoint spike uses pointwise,
  not almost-everywhere, equality. The countermodel for ancestry uses
  synthetic depth data, not a reconstruction of historical evidence.
