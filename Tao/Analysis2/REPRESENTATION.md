# Analysis II representations

## Sequences and real limits

On PDF 16 lines 5–9 and PDF 19–20, the starting index m is an integer
and the terms used have natural indices n ≥ m. A total map on ℕ extends
the given tail. Earlier values can always be filled with the first available
term at `m.toNat`. The bound `m ≤ (N : ℤ)` on the witness means a proof
uses only the prescribed terms. `RealConvergence` keeps the weak inequality
and the order of subtraction from the text. `realConvergence_iff` uses
ε/2 in one direction and raises a threshold to at least `m.toNat` in the
other to recover `Filter.Tendsto u Filter.atTop (𝓝 x)`, the representation
of Definition 6.1.5 in [Analysis I](../Analysis1/Chapter06/Convergence.lean).

## Metrics

On PDF 17 lines 9–20, `MetricLaws d` keeps the nonnegative range of the
curried real-valued distance as a separate field. This permits testing each
of (a)–(d) independently in Exercise 1.1.3. `SeparationCriterion` uses
nonnegativity in the reverse implication. `asMetricSpace` bundles the
same distance and `distLaws` recovers the printed laws for an existing
`MetricSpace`. Like Bartle and Sherbert §11.4 we keep d explicit so the
same set can carry several metrics. Subsets use `Subtype.val`, with no
nonemptiness assumption. Integer points use their injective real cast.
