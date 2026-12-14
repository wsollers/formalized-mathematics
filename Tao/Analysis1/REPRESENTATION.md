# Analysis I: mathematical conventions

Use the repository's pinned Mathlib. `Tao.lean` and `Tao/Analysis1.lean`
collect imports without changing the Lake configuration. A record's `file`
is relative to this directory. The namespace for Chapter 1 is
`Tao.Analysis1.Chapter01`. Each readable alias refers directly to the
source-labelled declaration; helpers and aliases do not add records.

## Chapter 1

- A series in a specified order is a limit of initial sums over
  `Finset.range n`, not an unconditional sum. The matrix in Example 1.2.5
  has finite support in each row and column. Both **iterated** sums exist;
  no joint summability is assumed.
- Compact interval integrals compute truncations. The improper integrals
  use `Tendsto` with independent cutoffs at the two ends of the real line.
  In Example 1.2.6 the reversed outer integral is independent of the value
  assigned to the divergent slice at zero.
- A punctured limit ignores the assigned value at its center. `limUnder`
  in an iterated limit is justified by convergence of the relevant inner
  limits, at least eventually in the outer variable.
- Coordinate derivatives use one-variable restrictions. Total
  differentiability on the plane is stronger, as shown by the diagonal
  test for the first partials in Example 1.2.11.
- In Example 1.2.13 the ambient plane is `EuclideanSpace ℝ (Fin 2)`.
  The Hausdorff bound concerns whole polygonal traces, while length is
  the sum of individual Euclidean edge lengths.

## Chapter 2

- In `Tao.Analysis1.Chapter02`, `ℕ` includes zero and `ℕ+` starts at
  one. `Generated` witnesses membership by a chain from zero. A model's
  carrier, point and total self-map encode the first two Peano requirements.
  `PeanoLaws` adds the other three, with induction over all predicates.
  This full induction, not a first-order fragment, supports the proof
  that arbitrary such presentations are isomorphic.
- The four-cycle and the five-state counters have different successors.
  Unsigned two-byte arithmetic wraps modulo 65536. The half grid uses
  `ℕ × Bool`, with the second coordinate selecting the extra half.
- `AddByCounting` and `MultiplyByAdding` recurse on the **left** input;
  `PowerByMultiplying` recurses on the exponent and starts at one even
  for base zero. Right-input laws connect the operations to Lean's
  ordinary arithmetic. `Positive` means nonzero. `GapLe` and `GapLt` use
  an additive witness, with distinct endpoints for strict comparison.
- `DivideByCounting q n` counts up to the dividend `n` with a carry at
  `q`. The reconstruction and remainder bound require a positive divisor.
  The comparison with `n / q` and `n % q` follows the independent proof.
- `Illustrations` is not an input to the arithmetic development. It
  handles the opening decimal questions by positional lists (units
  first) and limits of ordered truncations. For the aside on infinity,
  a p-adic number can have an unending digit expansion, not infinite
  norm. Induction by adding one fails on the full p-adic field.

## Chapter 3

- `Tao.Analysis1.Chapter03` uses `Set α` for subsets of a fixed type,
  subtypes for their elements and `ZFSet.{0}` for pure nested sets.
  Tagged sums distinguish atoms from sets in mixed examples. An object
  that is not a container gives `none`, not a negative membership test.
  The four number systems in the size example carry four distinct labels.
- The set axioms are properties of these representations. In particular,
  replacement in the pure model ranges over the small subtype of inputs
  having an output. Axiom 3.8 is a **hypothetical** comprehension scheme
  on a common object type with a membership relation. Its consequences
  are conditional and the Russell argument refutes it. Regularity uses
  `ZFSet.regularity` or, in a graded model, the least occupied level.
- “Range” in a function signature means codomain, not `Set.range`. A
  total single-valued relation determines a map by unique choice. A
  partial function retains both the chosen source and target subsets.
  The finite maps in Example 3.3.21 decode target labels by adding 3,
  2 and 3 respectively. “Two-to-one” in Remark 3.3.16 records a collision,
  not a claim about the exact size of every fiber.
- The power set is obtained from binary maps by replacing each with its
  fiber over one. In the reverse direction Exercise 3.5.11 starts with
  the ordinary subset construction on the product, separates functional
  graphs, then replaces them by the corresponding maps. It does not
  invoke the forward derivation. A family intersection starts from a
  chosen member, and its independence of that choice is proved.
- Position `i : Fin n` represents position `i.val + 1`. `ShiftCountingLabels`
  gives the equivalence with the inclusive interval from one through `n`.
  Tuples are functions, or surjections to their bundled exact range in
  Exercise 3.5.2. Flat and nested triples have different shapes connected
  by equivalences. Finite choice appends a final entry by induction;
  arbitrary choice uses `Classical.choose`.
- Exercise 3.5.12 assembles compatible finite traces. The stronger
  version constructs a least closed graph using only the Peano laws,
  without natural order or prior recursion. The complementary cut
  conditions (a)–(f), uniqueness of the cut and uniqueness of the
  restricted trace are separate results. The alternative numerals
  exercise uses this order-free construction.
- `Equinumerous` is existence of a bijection, even for infinite types.
  `HasCardinality X n` counts against one-based labels. Its bridge to
  `Nat.card` requires `Finite X`: zero by itself would also be returned
  for infinite types. Deletion closes the missing label explicitly;
  the counting laws for products, functions and disjoint sums give
  arithmetic identities by transporting counts through bijections.

## Chapter 4

- `Tao.Analysis1.Chapter04.Difference` quotients natural pairs by cross
  addition. `Fraction` quotients integer pairs by cross multiplication;
  the denominator is nonzero but may have either sign. The operations
  descend to these classes. The ring and field identities are proved on
  representatives. The maps `differenceValue` and `fractionValue` are
  bijections respecting arithmetic, allowing subsequent use of `ℤ` and
  `ℚ`. Reciprocal and division on classes require a nonzero argument
  and divisor respectively. A numerator belongs to a representative,
  not to the whole class.
- Integer comparison uses a natural increment. Positive rationals have
  positive integer numerator and denominator witnesses. Separate bridges
  relate the sign and difference comparisons to ordinary order.
  `RationalDistance` takes values in `ℚ`, not `ℝ`. `Close ε x y` includes
  positivity of `ε` and the **weak** distance bound. For nonpositive
  budgets the text's hypothetical comparison concerns the bound alone.
- Natural powers start at one, including at base zero. Negative powers
  require nonzero bases. The integer laws reduce to the natural laws by
  representing exponents as differences or splitting their signs.
- The floor interval follows from Chapter 2 division applied to the
  magnitude of the numerator, with a remainder adjustment for negative
  fractions. Infinite descent uses index zero; the counterexamples start
  at minus one and one. The missing square is proved by iterating the
  smaller natural solution, not by invoking irrationality over the reals.
- The gap arguments use rational lower sets with no rational least
  upper bound. Decimal index `n` counts fractional digits, so the displayed
  list starts at `n = 1`. Natural integer square roots give the digits.
  Approximation, the Cauchy bounds and the obstruction to a rational
  limit are expressed with rational tolerances only.
