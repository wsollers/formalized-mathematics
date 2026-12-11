# Representation requirements

Kaplansky/PROMPT.md is authoritative. Use Mathlib definitions and lemmas;
do not introduce replacement foundations or import Landau.


| Kaplansky | Lean and Mathlib |
|---|---|
| a set, inclusion (his `⊂` allows equality), proper inclusion | `A : Set α`, `A ⊆ B`, `A ⊂ B` |
| union, intersection, complement in `U`, power set | `∪`, `∩`, `U \ A`, `𝒫 A` |
| indexed union and intersection | `⋃ i, A i`, `⋂ i, A i` |
| partially ordered set | `[PartialOrder α]` |
| chain (a linearly ordered set); a chain inside a poset | `[LinearOrder α]`; `IsChain (· ≤ ·) S` |
| totally unordered subset | `IsAntichain (· ≤ ·) S` |
| upper bound, least upper bound, top, bottom | `upperBounds`, `IsLUB`, `IsGLB`, `IsTop`/`IsGreatest`, `IsBot`/`IsLeast` |
| lattice, complete, distributive, complemented, Boolean algebra | `Lattice`, `CompleteLattice`, `DistribLattice`, `ComplementedLattice`, `BooleanAlgebra` |
| "is a perfect replica of", isomorphic | `≃o` |
| function, one-to-one, onto, image, inverse image | `f : α → β`, `Function.Injective`, `Function.Surjective`, `f '' A`, `f ⁻¹' B` |
| relation, equivalence relation, Cartesian product | `α → α → Prop`, `Equivalence`/`Setoid`, `α × β`, `A ×ˢ B` |
| countable (includes finite) | `Set.Countable`, `Countable α` |
| finite, number of elements | `Set.Finite`, `Finset`, `Set.ncard` |
| cardinal number, `≤`, sum, product, power, `ℵ₀`, `c` | `Cardinal`, `Cardinal.mk`, `Cardinal.aleph0`, `Cardinal.continuum` |
| Zorn's lemma, axiom of choice | `zorn_le` and its relatives, `Classical.choice` |
| well-ordered set, ordinal number | `IsWellOrder`, `WellFoundedLT`, `Ordinal` |
| real numbers, rationals, positive integers | `ℝ`, `ℚ`, `ℕ+` or `{n : ℕ // 0 < n}` |
| reals with `±∞` | `EReal` |
| metric space, distance, open ball | `[MetricSpace α]`, `dist`, `Metric.ball` |
| open set, closed set, closure, interior | `IsOpen`, `IsClosed`, `closure`, `interior` |
| a sequence converges to `a` | `Filter.Tendsto u Filter.atTop (nhds a)` |
| Cauchy sequence, complete | `CauchySeq`, `CompleteSpace` |
| continuous, uniformly continuous, isometry, homeomorphism | `Continuous`, `UniformContinuous`, `Isometry`, `≃ₜ` |
| separable, dense | `TopologicalSpace.SeparableSpace`, `Dense` |
| compact, totally bounded | `IsCompact`/`CompactSpace`, `TotallyBounded` |
| diameter | `Metric.ediam`, with values in `ℝ≥0∞` (it is `0` on the empty set, as `DOMAIN_AUDIT.md` requires) |
| product metric (the maximum of the coordinate distances) | Mathlib's metric on `α × β`, which is that maximum |
| bounded continuous functions with the uniform metric | `BoundedContinuousFunction` |
| contraction, fixed point | `ContractingWith`, `Function.IsFixedPt` |
| nowhere dense, first category, Baire | `IsNowhereDense`, `IsMeagre`, `BaireSpace` |
| ring without assumed identity (Appendix 2), Boolean ring | `NonUnitalRing`, `BooleanRing` |

**Existence statements.** When the book says "every subset has a least upper
bound", state exactly that over `[PartialOrder α]`:
`∀ S : Set α, ∃ u, IsLUB S u`. Do not assume a `CompleteLattice` instance
when the theorem's point is to obtain one.

**When Kaplansky's definition differs from Mathlib's.** He defines a closed
set by sequences and treats compactness through sequences and limit points.
State each item with Mathlib's notion (`IsClosed`, `IsCompact`) and add one
bridge theorem per notion proving his wording equivalent in a metric space
(for example from `isSeqClosed_iff_isClosed`, and from
`UniformSpace.isCompact_iff_isSeqCompact`). Once per notion, not once per
item.

**Empty spaces.** Mathlib's `MetricSpace` allows the empty space. Keep it
allowed. Add `[Nonempty α]` or `S.Nonempty` only where `DOMAIN_AUDIT.md` or
a counterexample requires it, and record it there.
