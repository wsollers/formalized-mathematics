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
