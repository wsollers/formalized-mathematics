# Representation — Mathematical Analysis I

Use the edition and page table in [SOURCE.md](SOURCE.md). Chapter 1 covers
PDF 22–55, printed 1–34. Its namespace is
`Zoerich.MathematicalAnalysis1.Chapter01`. The folder spelling differs from
the printed name Zorich.

## Reading the inventory

- `exercise_1_3_8_a_4` means §1.3, Exercise 8(a), Example 4. Repeated
  labels are local to their section. `p039_l41` is a stable PDF page/line
  identifier; its inclusive source span can also include the setup. A
  cross-page span ends at the indicated line on the last page.
- The [manifest](coverage/manifest.json) counts source declarations, not
  helper definitions, auxiliary lemmas or the direct PascalCase aliases.
  `implemented` means a written construction or proof script;
  `referenced` means transparent reuse of Lean or Mathlib notions. A
  source item with multiple clauses can have one conjunction or equivalence.
  For instance, `exercise_1_3_5_ab` joins (a) and (b); (c)–(e) each give
  an equivalence with (a).
- Unresolved originals have no declaration or alias. The
  [issues register](coverage/issues.json) links each obstruction and
  correction separately, including explicit domain clarifications. Its
  exclusions concern exposition, not skipped mathematical problems.

## Chapter 1

**Logic and notation.** Use classical `Prop`, with Boolean truth tables
checked by cases. The letters in Table 1.1 have no assumed truth values.
The integral notation is a mesh-limit predicate for increasing intervals,
not a claim that all functions are integrable. A partition has points
`x 0` through `x n`; tags and widths run from 1 through `n`, including
both endpoints of each tag interval. Equal endpoints permit an empty sum.
The limit example uses `𝓝[≠] a` and target `𝓝 A`, matching the inequalities
and subsequent negation rather than the reversed display.

**Sets and diagrams.** The book's plain inclusion is `⊆`; proper inclusion
is `⊂`. `Set α` fixes an ambient type. Use `M \ A` for relative complement,
retaining membership in `M` throughout both De Morgan arguments; use `Aᶜ`
when the whole type is the ambient set. Predicate sets of a fixed type
do not give unrestricted internal comprehension. The seven figures are
represented by membership conditions, containments, image identities and
composition, not drawings. Cartesian geometries use closed segments, a
unit circle and closed disk, with product tori in four coordinates; square
diagonals are images of the repeated-coordinate map.

**Mappings and relations.** Domain and arrival are part of a function's
type. Subtypes express restrictions; `Set.range` records attained values.
Inverse images need no inverse. A bijective rule gives an `Equiv` and its
inverse. Relations use `SetRel`, with `R.comp S` meaning first `R`, then
`S`. Single-valuedness gives a map on the occupied domain; a graph over
the entire departure type additionally requires totality. Reflexivity
on the occupied carrier is distinguished from reflexivity everywhere.
Parallelism includes coincident lines. The order of repeated composition
uses `Function.iterate`, including the zeroth identity.

**Models and classification.** Radius and resistance are strictly positive.
Coordinates use `(x,t)` and the Lorentz inverse assumes `0 < c`, `|v| < c`.
The unguarded formula is just a term: Lean's totalized division and square
root do not extend its physical domain. The exercises retain empty and
singleton cases. Curves are parametrized on `[0,1]`, extended constantly
outside it so that outside values cannot distinguish paths. Length is
`eVariationOn` converted to a real only on the rectifiable subtype.
Reparametrization with pauses preserves length but need not preserve a
path. The divergent example uses a planar oscillating graph and the
harmonic series; the product metric already gives a lower bound from
the vertical coordinate.

Configurations are arrays indexed by `Fin n` and `Fin 3`; no norm is
assumed on the array in counting or classifying bare functions. Without
a prescribed motion, potential or allowed phase set, there is no unique
classification. The cardinality example is set-theoretic, not a claim of
continuous bijective motion. Conservation is along trajectories, not
across all initial conditions. Stability uses forward orbits; invariance
under one fixed bijection uses full two-sided orbits, without a closure
assumption. The autonomous-flow proof uses global existence and uniqueness
of trajectories, not a postulated composition law.

**Cardinals and internal sets.** Compare types in one universe by
`Cardinal.mk`. The positive integers are `ℕ+`; zero-based `ℕ` indexes
iterates and models the book's `N₀`. The interval bijection is given
both by Schröder–Bernstein and directly by an affine injection and
displacement of its difference layers, starting at zero.

The eight set principles are properties of Mathlib's `ZFSet`, not added
logical assumptions. Pairs use the Kuratowski encoding. Intersection is
bounded by the union, so the empty family gives the empty set. The least
inductive set is separated inside one inductive witness. For Exercise
3(a), induction comes from that leastness: transitivity and the union
of a successor give cancellation without using foundation, replacement,
cardinality or choice. The cardinal computations in 3(b) are separate.
The disjoint-family selection construction uses ambient choice; it is
not a proof of the independence assertion on PDF 50.
