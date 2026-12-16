# Source review decisions

The original 24 flags are listed below. The separate regularity question in Theorem 10.43(b′) is also settled. See [the Lean proof](Chapter10/StripConclusion.lean) and [the proof guide](RegularityArgument.md). Together these leave 19 refuted claims and five convention issues.

Page numbers refer to the printed third edition. Each link points to a Lean file containing the named declaration. The register in `coverage/issues.json` links each source ID to the evidence IDs. Only the transcription correction verifies an additional original. The other outcomes record counterexamples or specify a convention.

## Page 10 · P019L030.claim_P019L032_asPrinted (refuted)

Exponent one gives equality. Use the weak estimate for all positive exponents or the strict estimate above one.

- [PowerDifferenceStrictBoundFailsAtExponentOne](Chapter01/RealField.lean)
- [PowerDifferenceNonstrictBound](Chapter01/RealField.lean)
- [PowerDifferenceStrictBoundAboveExponentOne](Chapter01/RealField.lean)

## Page 11 · P020L039.claim_P020L040_asPrinted (convention)

A string denotes the supremum of its partial sums. It need not be the greedy string for that value, as repeating nines show.

- [RepeatingNinesDoNotRecoverGreedyIntegerPart](Chapter01/Decimals.lean)
- [EveryDecimalHasASupremumValue](Chapter01/Decimals.lean)

## Page 23 · P032L054.exercise_1_19_original (refuted)

Allow zero radius for coincident centers. Distinct centers give the required positive radius.

- [PositiveApolloniusRadiusFailsForEqualCenters](Chapter01/ExercisesGeometry.lean)
- [ApolloniusLocusWithNonnegativeRadius](Chapter01/ExercisesGeometry.lean)
- [ApolloniusSphereForDistinctCenters](Chapter01/ExercisesGeometry.lean)

## Page 42 · P051L010.cantor_gap_containment_original (refuted)

A negative segment rules out positive k. Allow integer k and keep m positive and the printed size condition.

- [PositiveIndexedCantorGapsCannotLieInNegativeSegment](Chapter02/PerfectSets.lean)
- [IntegerIndexedGapInsideEverySegment](Chapter02/GapContainment.lean)

## Page 45 · P054L036.exercise_2_24 (convention)

Here countable must include finite sets. Finite spaces cannot have a countably infinite dense subset.

- [FiniteSpacesHaveNoCountablyInfiniteDenseSubset](Chapter02/ExercisesSeparability.lean)
- [LimitPointCompactMetricSpacesHaveAtMostCountableDenseSubsets](Chapter02/ExercisesSeparability.lean)

## Page 45 · P054L043.exercise_2_25 (convention)

Use at most countable for the dense set and base, including finite compact spaces.

- [FiniteSpacesHaveNoCountablyInfiniteDenseSubset](Chapter02/ExercisesSeparability.lean)
- [CompactMetricSpacesHaveAtMostCountableDenseSubsetsAndBases](Chapter02/ExercisesSeparability.lean)

## Page 45 · P054L067.exercise_2_29 (convention)

Allow unbounded open intervals, including the whole line. A decomposition into disjoint bounded segments fails for the line.

- [WholeRealLineCannotBeDisjointUnionOfBoundedOpenSegments](Chapter02/ExercisesBaire.lean)
- [OpenRealSetsDecomposeIntoCountablyManyDisjointOpenIntervals](Chapter02/ExercisesBaire.lean)

## Page 49 · P058L015.bound_maximum_original (transcription)

The enlarged scan on printed page 49 shows ≤. The earlier strict reading was a transcription error. The maximum itself is a valid upper bound.

- [PrintedMaximumBound](Chapter03/MaximumBound.lean)
- [InitialMaximumCanAttainThePrintedBound](Chapter03/SequenceExamples.lean)

## Page 64 · P073L003.factorial_majorant_strict_original (refuted)

The first two comparisons are equalities. Strict comparison holds from the third index.

- [FactorialStrictMajorantSmallIndexCounterexamples](Chapter03/EulerNumber.lean)
- [CorrectedNonStrictFactorialGeometricMajorant](Chapter03/EulerNumber.lean)
- [StrictFactorialGeometricMajorantFromThirdIndex](Chapter03/EulerNumber.lean)

## Page 67 · P076L003.ratio_majorant_strict_original (refuted)

Equality holds at N. Use a weak inequality there and the strict one for later indices.

- [RatioGeometricMajorantIsEqualityAtInitialIndex](Chapter03/RootRatioTests.lean)
- [CorrectedRatioGeometricMajorant](Chapter03/RootRatioTests.lean)

## Page 68 · P077L006.root_ratio_inconclusive_original (refuted)

The constant sequence has root limit one and satisfies the divergence branch of the ratio test. Only convergence dominance follows.

- [RootInconclusiveButRatioDivergentCounterexample](Chapter03/RatioRootInequalities.lean)
- [RootTestDominatesRatioConvergenceCriterion](Chapter03/RatioRootInequalities.lean)

## Page 80 · P089L049.tauber_strict_zero_bound_original (refuted)

The zero sequence with bound zero refutes strictness. Choose a positive bound for the strict estimate.

- [ZeroBoundRefutesPrintedStrictTauberianEstimate](Chapter03/ExercisesCesaro.lean)
- [PrintedStrictTauberianBlockEstimateWithPositiveBound](Chapter03/ExercisesCesaro.lean)

## Page 98 · P107L014.printed_finite_agreement_original (refuted)

On a singleton the printed condition is vacuous. Require a nontrivial punctured approach for finite agreement.

- [IsolatedPointAdmitsEveryPrintedLimit](Chapter04/InfiniteLimits.lean)
- [FiniteExtendedLimitAgreesWithMetricLimit](Chapter04/InfiniteLimits.lean)

## Page 98 · P107L020.printed_unique_original (refuted)

At an isolated point every value qualifies. Require a nontrivial punctured approach for uniqueness.

- [IsolatedPointAdmitsEveryPrintedLimit](Chapter04/InfiniteLimits.lean)
- [ExtendedLimitUniqueOnProperApproach](Chapter04/InfiniteLimits.lean)

## Page 115 · P124L033.exercise_5_13 (convention)

For arbitrary real exponents interpret the amplitude as the absolute value raised to that exponent on both sides of zero. This fixes all seven thresholds.

- [EvenOscillatoryPower](Chapter05/PowerDerivatives.lean)
- [OscillatoryContinuityAndDifferentiability](Chapter05/PowerDerivatives.lean)
- [FirstDerivativeAndSecondDerivativeThresholds](Chapter05/PowerRegularity.lean)
- [SecondDerivativeBoundAndContinuity](Chapter05/PowerRegularity.lean)

## Page 118 · P127L016.exercise_5_25 (refuted)

Linear data reach the root immediately. The sequence decreases strictly only while above the root. The reciprocal bound needs a positive constant.

- [LinearNewtonIterationStopsImmediately](Chapter05/NewtonStep.lean)
- [NewtonMonotoneConvergenceAndQuadraticBound](Chapter05/NewtonConvergence.lean)
- [NewtonDoublyExponentialErrorEstimate](Chapter05/NewtonConvergence.lean)

## Page 195 · P204L031.stirling_negative_asPrinted (refuted)

The kernel vanishes at the cutoff. Its lower bound on the entire negative half-line is zero.

- [StirlingCutoffCounterexample](Chapter08/Rescaling.lean)
- [StirlingNegativeBound](Chapter08/Stirling.lean)

## Page 220 · P229L030.contraction_asPrinted (refuted)

The identity on the empty complete space has no fixed point. Assume a nonempty space as in the first step of the proof.

- [EmptyContraction](Chapter09/Contraction.lean)
- [ContractionFixedPoint](Chapter09/Contraction.lean)

## Page 244 · P253L036.exercise_9_31_asPrinted (refuted)

The two quartic examples have the same quadratic Taylor polynomial with a nonzero second derivative. One has a local minimum and the other has no extremum. Quadratic data alone cannot classify this case.

- [QuadraticClassification](Chapter09/Degenerate.lean)
- [DegenerateQuartics](Chapter09/Degenerate.lean)

## Page 247 · P256L042.simplex_strip_asPrinted (refuted)

The discrepancy set can have a hole. Containment in a strip of the stated width gives the integral estimate.

- [GapInDiscrepancySet](Chapter10/Cutoff.lean)
- [SimplexStrip](Chapter10/Cutoff.lean)
- [SimplexSliceError](Chapter10/SimplexApprox.lean)

## Page 303 · P312L041.open_interval_jump_asPrinted (refuted)

For a unit jump at equal endpoints the expression is negative on the empty set. Require distinct endpoints in the open interval formula.

- [DegenerateIntervalJump](Chapter11/Stieltjes.lean)
- [StieltjesContent](Chapter11/Stieltjes.lean)

## Page 306 · P315L035.measure_metric_asPrinted (refuted)

The whole line has infinite distance from the empty set. The quotient uses an extended metric.

- [UnboundedMeasureDistance](Chapter11/SetLimits.lean)
- [MeasureMetricQuotient](Chapter11/MeasureDistance.lean)

## Page 330 · P339L009.theorem_11_42_arbitrary_asPrinted (refuted)

On an incomplete space an arbitrary reassignment on a null set can destroy measurability. Use a measurable modification.

- [NullModificationCounterexample](Chapter11/Representatives.lean)
- [MeasurableNullModification](Chapter11/Representatives.lean)

## Page 334 · P343L038.exercise_11_18_asPrinted (refuted)

The zero first function gives equality even for a nonzero second function. Include this case separately.

- [ZeroFirstSchwarzCounterexample](Chapter11/Square.lean)
- [SchwarzEquality](Chapter11/Equality.lean)
