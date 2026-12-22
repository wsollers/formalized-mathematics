# Conventions

Positive integers use `ℕ` with a bound or `ℕ+`; signed division and residues
use `ℤ`, `/`, `%` and `Int.ModEq`. The gcd and lcm are nonnegative. The
book's divisors exclude zero, unlike general Lean divisibility. `Equivalence`
uses a relation on the carrier. A mapping's printed range is its codomain;
the image uses `Set.range`. Composition applies the rightmost map first.

Group identity is `1` or `0` in additive notation. Group order is `Nat.card`
for finite carriers; `orderOf` uses zero for infinite order. Modular rings
are `ZMod n`; their units are `(ZMod n)ˣ`. Dihedral parameter n counts sides,
not elements. `Subgroup`, `MulEquiv` and `MonoidHom` retain their ambient
group structures. For a ring not assumed to have unity use `NonUnitalRing`;
use non-unital morphisms when preservation of unity is not required. Fields
and domains have nontrivial carriers. `Polynomial K` denotes formal polynomials,
not functions on K. Scalar actions on a field extension use `Algebra`.

For symmetry, `EuclideanSpace ℝ (Fin n)` carries the Euclidean metric.
Symmetries are bijective isometries preserving a set. Frieze examples
use explicit coordinate maps; satisfying the relations alone does not
prove a classification. Orbits are quotients by `MulAction.orbitRel`.
Cayley arcs multiply on the right. A Hamiltonian enumeration is a
bijection indexed by `Fin n`, and the cyclic last step uses `finRotate`.

A linear code is a subspace of `Fin n → F`. Weight and distance are
`hammingNorm` and `hammingDist`; a nonzero codeword must attain a stated
minimum. A syndrome is a linear map; its equality criterion assumes that
the kernel is the code. Coset leaders need not be unique. The dual is
the orthogonal complement for the identity matrix over the given field,
not a positive-definite real inner product.

The finite Galois correspondence uses intermediate fields and the
subgroups fixing them. Parts of the theorem use finite Galois extensions
directly; a splitting field over a finite or characteristic-zero field
is separable and normal. Polynomial Galois groups act on the canonical
splitting field. A radical tower has finitely many indexed generators,
each with a positive power in the field of earlier generators. Group
solvability uses `IsSolvable`; the bridge from the book's subnormal series
criterion remains open. Cyclotomic polynomials are over `ℤ` or `ℚ`, with
explicit coefficient maps to `ℂ`. `expand R m` denotes substitution of
`X ^ m` for `X`; a displayed exact quotient is proved by multiplication.
