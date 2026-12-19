# Representation

The book import is `Hunter.AnIntroductionToRealAnalysis`. Declarations live in
the chapter namespace. Numbered IDs use the label and kind; `pNNN_lNN` is a
PDF page and extraction line. Each covered declaration has a direct PascalCase
alias. Helpers and bridges are not counted twice.

## Chapter 1

- `Bounds` uses `BddBelow` and `BddAbove` jointly, with `IsGLB` and `IsLUB`
  for optimality and `IsLeast` and `IsGreatest` for membership. Claims about
  `sInf` and `sSup` use the relevant existence hypotheses. The irrational cut
  lives in `ℚ`, with comparisons after casting to `ℝ`.
- `Sequences` uses `Filter.Tendsto` at `atTop`. A sequence indexed from one
  stores its first entry at Lean index zero; `counting i = i + 1` in `ℝ`.
  The strict cutoff in 1.9 applies to `m + 1` and `n + 1`. `reciprocal` begins
  at 1; `tailReciprocal` begins at 1/2.
- `Neighborhoods` bridges centered intervals to `𝓝`, `interior` and
  `frontier`. `RelativeOpen A B` uses an ambient trace; `relativeOpen_iff_subtype`
  connects this to the subtype topology when `B ⊆ A`. A relative neighborhood
  must itself lie in `A`, in addition to membership in `𝓝[A] x`. Open intervals
  in the decomposition are nonempty open order-connected sets, allowing rays
  and the whole line. The nonempty case reuses the repository draft
  `Bruckner.ElementaryRealAnalysis.Chapter04.theorem_4_15`.
- `ClosedSets` relates `IsSeqClosed` and `IsClosed`. `DerivedSets` uses
  `derivedSet` and `AccPt` for sets, distinguishing them from `MapClusterPt`
  for sequences, which permits repeated values. Isolation is membership
  outside the derived set. In 1.32 the endpoints satisfy `a < b`; 1.36 also
  addresses singleton intervals.
- `Compactness` relates `IsSeqCompact` and `IsCompact`. Covers use index
  families; a finite selection uses a `Finset` of indices. `Covers` defines
  `initialUnion U n` on indices 0 through `n` inclusive. The integer bands
  have centers `1` through `n + 1`; the dyadic index really starts at zero.
  `window_formula` identifies the window with the centered radius convention.
  The exact enlarged union distinguishes large radii from the coverage claim.

## Chapter 2

- `Limits` uses total representatives `f : ℝ → ℝ`, but the input filter
  `approach A c = 𝓝[A \ {c}] c` ignores values off the domain and at `c`
  (`p015_l14`). The standing assumption `c ∈ derivedSet A` is equivalent to
  this filter being nontrivial. The neighborhood test permits supersets of
  deleted intervals; exact deletion additionally excludes `c`.
- `approachesIn` requires every term to lie in the deleted domain. The bad
  sequence and the samples in `Counterexamples` use Chapter 1's indexing:
  `counting i = i + 1`. `sample θ` takes reciprocals of arguments spaced by
  `2π` starting at `θ + 2π`. The sign function is `Real.sign`.
- `Directions` restricts `𝓝[>] c`, `𝓝[<] c`, `atTop` and `atBot` by
  intersecting with `𝓟 A`. Definition 2.9 retains accumulation in `A` as
  stated; the side test itself is vacuous on an absent side. `side_neBot`
  gives the exact side-specific conditions, and `tails_neBot` gives the
  corresponding unboundedness conditions. `p018_l19` works for any target
  filter and any countably generated source filter with a domain restriction;
  for all-term one-sided samples use `𝓝 c` with `A ∩ Ioi c` or `A ∩ Iio c`.
  Reciprocal substitutions pull back the domain and preserve nontriviality.
- `InfiniteExamples` treats infinities as filters, never real values.
  `swings` expresses excursions beyond every upper and lower threshold in
  every filter neighborhood. The reciprocal and its product with the sine
  wave have different one-sided behavior.
- `Bounds` uses a nonnegative uniform bound on the specified set, with the
  image criterion also valid for the empty set. `Laws` gives direct error
  estimates for sums and products. A nonzero denominator limit makes zeros
  eventually absent; the quotient limit holds on its natural domain, whose
  deleted filter equals the original one. Order and squeeze require the
  comparisons only on the specified domain.
