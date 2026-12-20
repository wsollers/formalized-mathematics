# Representation

The book belongs to both Gerd Laures and Markus Szymik. Its Lean namespace
is `Laures.ABasicCourseInTopology.ChapterNN`. Source-based declarations
have readable `abbrev` aliases. The ledger records a source item once,
not its auxiliary lemmas. `implemented` means a draft with a proof or a
new construction; `referenced` means direct reuse of an existing notion.
Neither status indicates successful elaboration.

## Chapter01

- `definition_1_1_1` keeps the real distance explicit when comparing
  metrics on the same type. `metricOf` builds a `MetricSpace` from its laws.
  `EuclideanSpace ℝ (Fin n)` uses Euclidean length. The ordinary real
  product uses the maximum distance, with `WithLp` for the other two.
- Use `𝓝`, `Filter.Tendsto` and `SeqContinuous` (preservation of the
  specified limit). Positive reciprocal radii and terms start at `n + 1`.
  Adjacent generators for a nonempty set of size `n + 1` use `Fin n`;
  `Fin` shifts the labels down by one. Permutation multiplication composes
  right to left. Prime orders use `padicValInt` away from zero. A complete
  ring with a dense isometric integer embedding models the completion.
- Paths are continuous maps on the closed unit interval with its volume
  measure. The integral metric is pulled back from real `L²`, not the
  quotient of paths by an extra identification. `continuousFor` writes
  the metric criterion without installing two competing instances.
- Mathlib orders topologies by reverse inclusion of open families:
  `⊥` is discrete, `⊤` indiscrete. Use `closure`, `interior` and `frontier`;
  the boundary formula is relative to the closure. The supplement's
  accumulation points are adherent points, not punctured limit points.
  `IsClosedMap` and `IsOpenMap` are paired with continuity where required.
- For finite spaces encode `x ⤳ y` by a Boolean table: any open containing
  `y` contains `x`. Reflexive transitive tables recover exactly the finite
  topologies. `Classifies` requires existence and uniqueness up to an actual
  homeomorphism. The nine-point example uses three directed chains, not a
  permutation action on the three-point carrier of the first question.
- Objects and arrows may have separate universes. Write `f ≫ g` for
  applying `f` before `g`. Use `CategoryTheory.Aut`, `TopCat`, `ModuleCat`
  and the one-object category `SingleObj`. Order comparability means an
  arrow in at least one direction, unique in its hom-set. The vertices of
  the ordinal category `[n]` are `Fin (n + 1)`.
