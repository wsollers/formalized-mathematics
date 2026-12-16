# Corrected statements in source order

These 24 formulations are separate from the original claims and [review decisions](RESOLUTIONS.md). Each source ID keeps its original page and line span. The correction adds the suffix `.corrected`. Proof links give the direct Lean aliases. Multiple links cover separate parts or complementary forms of the correction.

## Correction · P019L030.claim_P019L032_asPrinted

Printed page 10 · PDF 19, lines 30–33

For 0 < a < b and n ≥ 1, bound bⁿ − aⁿ by n(b − a)bⁿ⁻¹ from above. The inequality is strict for n > 1.

[PowerDifferenceNonstrictBound](Chapter01/RealField.lean) · [PowerDifferenceStrictBoundAboveExponentOne](Chapter01/RealField.lean)

## Convention · P020L039.claim_P020L040_asPrinted

Printed page 11 · PDF 20, lines 39–40

Interpret a decimal string as a representation of the unique limit and supremum of its partial sums. All truncations agree with the greedy expansion exactly when there are arbitrarily late digits below nine.

[DecimalValueAndConvergence](Chapter01/DecimalConvention.lean) · [GreedyExactlyWithoutTrailingNines](Chapter01/DecimalConvention.lean)

## Correction · P032L054.exercise_1_19_original

Printed page 23 · PDF 32, lines 54–58

The locus has center (4b − a)/3 and radius 2‖b − a‖/3. Allow radius zero, or require distinct centers for a positive radius.

[ApolloniusLocusWithNonnegativeRadius](Chapter01/ExercisesGeometry.lean) · [ApolloniusSphereForDistinctCenters](Chapter01/ExercisesGeometry.lean)

## Correction · P051L010.cantor_gap_containment_original

Printed page 42 · PDF 51, lines 10–15

For positive m with 3⁻ᵐ < (β − α)/6, some integer k gives a middle-third gap inside (α,β) disjoint from the Cantor set.

[IntegerIndexedGapInsideEverySegment](Chapter02/GapContainment.lean)

## Convention · P054L036.exercise_2_24

Printed page 45 · PDF 54, lines 36–41

If every infinite subset of a metric space has a limit point, the space has an at-most-countable dense subset, allowing finite spaces.

[LimitPointCompactMetricSpacesHaveAtMostCountableDenseSubsets](Chapter02/ExercisesSeparability.lean)

## Convention · P054L043.exercise_2_25

Printed page 45 · PDF 54, lines 43–45

Every compact metric space has an at-most-countable dense subset and an at-most-countable base.

[CompactMetricSpacesHaveAtMostCountableDenseSubsetsAndBases](Chapter02/ExercisesSeparability.lean)

## Convention · P054L067.exercise_2_29

Printed page 45 · PDF 54, lines 67–68

Every open subset of ℝ is a union of an at-most-countable pairwise disjoint family of nonempty open intervals. Allow unbounded intervals and ℝ itself.

[OpenRealSetsDecomposeIntoCountablyManyDisjointOpenIntervals](Chapter02/ExercisesBaire.lean)

## Correction · P073L003.factorial_majorant_strict_original

Printed page 64 · PDF 73, lines 3–8

The factorial partial sum is bounded above by the geometric majorant for every n. The inequality is strict from n = 3 onward.

[CorrectedNonStrictFactorialGeometricMajorant](Chapter03/EulerNumber.lean) · [StrictFactorialGeometricMajorantFromThirdIndex](Chapter03/EulerNumber.lean)

## Correction · P076L003.ratio_majorant_strict_original

Printed page 67 · PDF 76, lines 3–4

For positive β and strict one-step ratio estimates from N onward, the geometric upper bound is weak for n ≥ N and strict for n > N.

[CorrectedRatioGeometricMajorant](Chapter03/RootRatioTests.lean)

## Correction · P077L006.root_ratio_inconclusive_original

Printed page 68 · PDF 77, lines 6–8

For eventually nonzero terms, a ratio limsup below one forces a root limsup below one. A root limsup of one rules out ratio-test convergence, without ruling out ratio-test divergence.

[RootTestDominatesRatioConvergenceCriterion](Chapter03/RatioRootInequalities.lean)

## Correction · P089L049.tauber_strict_zero_bound_original

Printed page 80 · PDF 89, line 49

Choose a positive bound M on the weighted differences. For ε > 0 and n ≥ ε, the block in the Tauberian argument can be chosen with strict error below Mε.

[PrintedStrictTauberianBlockEstimateWithPositiveBound](Chapter03/ExercisesCesaro.lean)

## Correction · P107L014.printed_finite_agreement_original

Printed page 98 · PDF 107, lines 14–15

Require a nontrivial punctured approach. For finite arguments and values, the resulting extended limit agrees with the metric definition.

[FiniteExtendedLimitAgreesWithMetricLimit](Chapter04/InfiniteLimits.lean)

## Correction · P107L020.printed_unique_original

Printed page 98 · PDF 107, lines 20–25

Two extended limits along the same nontrivial punctured approach coincide.

[ExtendedLimitUniqueOnProperApproach](Chapter04/InfiniteLimits.lean)

## Convention · P124L033.exercise_5_13

Printed page 115 · PDF 124, lines 33–50

Use |x|ᵃ sin(|x|⁻ᶜ) off zero and value zero at zero, with c > 0. The seven thresholds in order are a > 0, a > 1, a ≥ 1+c, a > 1+c, a > 2+c, a ≥ 2+2c and a > 2+2c.

[OscillatoryContinuityAndDifferentiability](Chapter05/PowerDerivatives.lean) · [FirstDerivativeAndSecondDerivativeThresholds](Chapter05/PowerRegularity.lean) · [SecondDerivativeBoundAndContinuity](Chapter05/PowerRegularity.lean)

## Correction · P127L016.exercise_5_25

Printed page 118 · PDF 127, lines 16–52

Retain the root, tangent, convergence, fixed-point and cube-root results. Require strict descent and an interior Taylor point only while above the root. With A = M/(2δ) ≥ 0 and e₀ the initial error, 0 ≤ eₙ ≤ A^(2ⁿ−1) e₀^(2ⁿ), including A = 0.

[NewtonUniqueInteriorRoot](Chapter05/NewtonStep.lean) · [TangentInterceptAndFixedPoint](Chapter05/NewtonStep.lean) · [NewtonMonotoneConvergenceAndQuadraticBound](Chapter05/NewtonConvergence.lean) · [ExactNewtonError](Chapter05/NewtonStep.lean) · [NewtonErrorIncludingZeroCurvature](Chapter05/NewtonCorrection.lean) · [NewtonDoublyExponentialErrorEstimate](Chapter05/NewtonConvergence.lean) · [NewtonMapDerivativeVanishesAtRoot](Chapter05/NewtonConvergence.lean) · [NewtonCubeRootAlternatingEscape](Chapter05/CubeRoot.lean)

## Correction · P204L031.stirling_negative_asPrinted

Printed page 195 · PDF 204, line 31

For x > 0 and s < 0 the kernel is nonnegative and strictly below exp(−s²). It is positive exactly for s > −√(x/2).

[StirlingPositivityExactlyAboveCutoff](Chapter08/StirlingCorrection.lean)

## Correction · P229L030.contraction_asPrinted

Printed page 220 · PDF 229, lines 30–35

Every contraction of a nonempty complete metric space into itself has exactly one fixed point.

[ContractionFixedPoint](Chapter09/Contraction.lean)

## Correction · P253L036.exercise_9_31_asPrinted

Printed page 244 · PDF 253, lines 36–41

At a critical point of a C³ real function on an open subset of ℝⁿ, assume an injective Hessian. A local minimum occurs exactly when the quadratic Taylor polynomial exceeds the constant term in every nonzero direction. Reverse the sign for a maximum. Both signs characterize the absence of an extremum.

[ExtremaFromNonsingularTaylorPolynomial](Chapter09/SecondDerivative.lean)

## Correction · P256L042.simplex_strip_asPrinted

Printed page 247 · PDF 256, lines 42–44

The discrepancy set lies in a strip of width δ in the sliced coordinate, so the absolute slice error is at most δ times a uniform bound on the function.

[SimplexStrip](Chapter10/Cutoff.lean) · [SimplexSliceError](Chapter10/SimplexApprox.lean)

## Correction · P290L041.theorem_10_43_b_converse

Printed page 281 · PDF 290, lines 41–45

A C¹ divergence-free field on an open set C²-equivalent to a convex domain has a C¹ vector potential.

[DivergenceFreeC1Potential](Chapter10/Curl.lean)

## Correction · P312L041.open_interval_jump_asPrinted

Printed page 303 · PDF 312, lines 41–47

For a ≤ b the open interval content equals max(α(b−) − α(a+), 0). The other three endpoint formulas remain valid at equal endpoints.

[StieltjesContent](Chapter11/Stieltjes.lean) · [OpenStieltjesContentIncludingEmptyInterval](Chapter11/CorrectedMeasures.lean)

## Correction · P315L035.measure_metric_asPrinted

Printed page 306 · PDF 315, lines 35–41

Quotient by zero symmetric-difference distance to obtain an extended metric. Each component at finite distance from a fixed class has an ordinary metric given by the same distances.

[MeasureMetricQuotient](Chapter11/MeasureDistance.lean) · [MetricOnFiniteDistanceComponent](Chapter11/CorrectedMeasures.lean)

## Correction · P339L009.theorem_11_42_arbitrary_asPrinted

Printed page 330 · PDF 339, lines 9–10

A measurable modification of a square-integrable function on a null set preserves square integrability and has zero L² distance from the original. If the measure is complete, arbitrary null modifications qualify.

[MeasurableNullModification](Chapter11/Representatives.lean) · [ArbitraryNullModificationOnCompleteSpace](Chapter11/CorrectedMeasures.lean)

## Correction · P343L038.exercise_11_18_asPrinted

Printed page 334 · PDF 343, lines 38–43

Equality in integral Schwarz holds exactly when f vanishes almost everywhere or g is a scalar multiple of f almost everywhere.

[SchwarzEquality](Chapter11/Equality.lean)
