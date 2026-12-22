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
