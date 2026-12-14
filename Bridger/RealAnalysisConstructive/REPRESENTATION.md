# Mathematical conventions

The root imports are `Bridger.lean` and `Bridger/RealAnalysisConstructive.lean`.
Files in the manifest are relative to this directory. Chapter 0 uses namespace
`Bridger.RealAnalysisConstructive.Chapter00`. Labels of the form `p021_l44`
refer to one-based PDF pages and extraction lines, not printed labels.
Each PascalCase alias names its source declaration directly.

## Chapter 0

- The introduction's interval families use closed rational endpoint pairs.
  Self-intersection excludes reversed endpoints. The overlap proof uses the
  maximum of the two lower endpoints; precision can be supplied by a selector.
  These are preview conditions, not an identification of families with `ℝ`.
- For the introduction's analytic statements, `ℝ` is an external model.
  The bound uses half a supplied unit-tolerance radius. Half-radius samples
  produce compatible intervals independently of the classical `Dense.extend`
  bridge, which also satisfies the enclosures. Finite punctures use a
  nondegenerate closed interval so the remainder is dense. Bounded change uses
  a supplied uniform first-order remainder radius and a finite mesh, not a
  pointwise mean-value witness. The quotient excludes equal arguments.
- `ℕ` starts at zero. `Finset.range n` indexes the odd terms `2*i+1` and
  positive squares `(i+1)^2`. The induction principles are stated for sets.
  `Difference` represents integer differences of naturals. `same` balances
  sums without subtraction. The primary project laws use natural arithmetic
  before relating this representation to `ℤ`.
- `Fraction` keeps signed integer denominators with nonzero evidence, even
  for unreduced pairs. `same` is cross-product equality, not structural
  equality. `val` relates it to `ℚ`; `present` goes back. The comparison
  algorithm accounts for denominator signs, then compares signed integers.
  Its cost counts three-way digit comparisons, not arithmetic or bit operations.
  Repeated midpoints give explicit interior points and exact dyadic gaps.
- The triangle inequality for fractions scales by the absolute denominator
  product and uses the integer result. Power inequalities are stated for
  ordered rings where possible, with positive integer exponents indexed by
  positive naturals. Bernoulli's ordinary one-step proof uses `x ≥ -1`;
  the wider range uses Mathlib's two-step argument.
- Polynomial divisibility uses a recursive quotient in a commutative ring
  and two indeterminates over `ℤ`. `Nat.fib` agrees at indices 1 and 2;
  index 0 is auxiliary in the prefix induction. Escape uses a norm so the
  estimate applies to complex sequences. Consecutive products include
  arbitrary signed starting values and the empty product. The last figure
  uses inclusive finite index ranges starting at one.

## Chapter 1

`Bridger.RealAnalysisConstructive.Chapter01` uses the following conventions.

- `Q` is `NonemptyInterval ℚ`. Its order is inclusion, whereas `sep I J`
  means that the right endpoint of `I` is strictly below the left endpoint
  of `J`. Thus touching closed intervals meet. `times` uses the hull of all
  four corner products. Products of families use independent choices of
  factors, even for a repeated family.
- `Fam` is a set of rational intervals. `consistent` means pairwise
  intersection, `compatible` means cross-intersection, and `fine` asks for
  width strictly below each supplied positive rational tolerance. `Number`
  retains the family and proofs of fineness and consistency. Its setoid
  equality `≈` is compatibility, not structural equality. `embed` uses a
  singleton, and `maximal` saturates a presentation without changing its value.
- Strict order has a separating interval pair as witness. Weak order denies
  separation in the other direction. `apart` is a strict sign disjunction;
  inverses and quotients require this witness and use only separated input
  intervals. No linear-order instance for `Number` chooses an exact sign.
  The epsilon alternatives use rational comparisons, and approximate finite
  extrema use rational samples. Existence proofs in `Prop` express witness
  guarantees, not an executable selector for an arbitrary set of intervals.
- `halves` bisects a rational bracket. `rootBox` starts at index zero with
  the sorted pair for 1 and the radicand; the next lower endpoint is the
  radicand divided by the average. For the alternating sums, term `i` in a
  `Finset.range` represents term `i+1` in the text. Panel `n` has the even
  and following odd partial sums as endpoints.
- `val` in `Interpretation` is an external real model using the supremum of
  the lower endpoints. Each member supplies an upper bound and shows
  nonemptiness. The comparison, equality and operation lemmas justify
  transferring algebraic identities and identifying analytic constants.
  The model's classical weak disjunction is not a uniform constructive
  procedure for selecting a weak sign.
- `RBox` has ordered `Number` endpoints; `liftQ` changes the membership
  domain from rational points to real presentations. `limitBoxes` takes
  **all** rational overspreads of members, not a single rounded choice.
  The thirds construction supplies fineness, and endpoint comparisons
  supply consistency and the common point. Uniqueness is up to `≈`.
  Arithmetic of limiting families transfers fineness via rational
  overspreads of the real operations. The denominator must be a unit.
- In the appendix `P : ℕ → Bool` supplies the signs; only positive indices
  enter the sum. `goldBox P n` centers at the sum through `N = n+1` with
  radius `2^(1−N)`. A later prime gives a zero digit by doubling that prime,
  so even arbitrary signs cannot cancel a first nonzero digit. `alarm m`
  tests all positive inputs through `m`. The appendix distinguishes this
  bounded test and the epsilon alternatives from exact trichotomy.
