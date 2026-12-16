# Build

Use the repository's pinned Lean/Lake toolchain. From the repository root:

```powershell
./Rudin/build.ps1
./Rudin/PrinciplesOfMathematicalAnalysis/build.ps1
```

```bash
bash ./Rudin/build.sh
bash ./Rudin/PrinciplesOfMathematicalAnalysis/build.sh
```

The root build includes Rudin automatically. `lake build Rudin` also builds
the author library. Add `-DryRun` or `--dry-run` to preview cascading commands.

The Chapter 1 cascade builds `Introduction`, `OrderedSets`, `Bounds`, `Fields`,
`RealField`, `Decimals`, `ExtendedReals`, `ComplexNumbers`, `Schwarz`, `EuclideanSpaces`, `DedekindCuts`, `CutAddition`, `CutOrder`, `CutMultiplication`, `CutField`, `CutRationals`, `Exercises01`, `Exercises02`, `ExercisesGeometry`, and `WeakCuts`,
then the chapter aggregate.
Book and author aggregates follow.

```powershell
./Rudin/PrinciplesOfMathematicalAnalysis/Chapter01/build.ps1
./scripts/check_rudin.ps1 -Source <external-source-cache.json>
python -m unittest discover -s scripts -p test_rudin_coverage.py -v
```

Read and regenerate source metadata without storing source text in Git:

```powershell
python scripts/read_rudin.py --output <external-source-cache.json>
python scripts/inventory_rudin.py <external-source-cache.json>
```

The reader verifies the supplied PDF hash and reads the existing legacy OCR;
it does not repair Librarian or run ingestion. See `SOURCE.md` for provenance.

Cross-platform coverage command:

```bash
python scripts/check_rudin_coverage.py --source <external-source-cache.json> --build
```

This checks source accounting, declarations, aliases, dependency acyclicity,
proof policy and compiler-reported axioms. Logs and per-constant assumptions
are in `.lake/rudin-coverage/`. Entries become `verified` only after this check
passes for the current Lean files. An incremental pass is not a complete-book
acceptance result. Use `--require-complete` with `--source` and `--build` for
strict acceptance. This fails because 19 original assertions are refuted and five depend on conventions.

To require a complete inventory, verified supporting declarations and a verified proof or an evidence-backed review decision for every item, run one of the following commands.

```powershell
./scripts/check_rudin.ps1 -RequireResolved -Source <external-source-cache.json>
python scripts/check_rudin_coverage.py --source <external-source-cache.json> --build --require-resolved
```

For the [corrected formulations](CORRECTIONS.md) use either command below. This runs the resolution audit and checks each correction against the reviewed register and the new compiler report. Each proof must be a theorem or lemma with its direct alias audited.

```powershell
./scripts/check_rudin.ps1 -RequireCorrected -Source <external-source-cache.json>
python scripts/check_rudin_coverage.py --source <external-source-cache.json> --build --require-corrected
```

No check counts a counterexample as verification of the source claim. Rudin checks the normalized SHA-256 of the navigation README tracked in 514ac64.

The Chapter 2 cascade discovers all its Lean modules, including the exercise
files through `ExercisesBaire`, and builds the chapter aggregate before the
book and author. Run cascades and the compiler coverage audit sequentially:
concurrent Lake builds can contend for the same Windows output files.

The Chapter 2 checkpoint covers the source through PDF 55 / printed page 46.
Four disputed Chapter 2 originals remain inventoried with separate proofs of
counterexamples and valid/corrected conclusions. This is not strict acceptance
of every printed assertion, nor full-book acceptance.

Chapter 3 uses the same cascading scripts at `Chapter03/build.ps1` and
`Chapter03/build.sh`. Its aggregate is imported by the book entry point.
The current checkpoint compiles the sequence modules and source-ordered series
modules through ExercisesRationalCompletion, including EulerTranscendence and the conditional
Cauchy square counterexample. It also builds RiemannShuffle, RiemannBlocks,
RiemannThresholds, RiemannEndpointLimits, RiemannBlockLimits, RiemannRearrangement,
and AbsoluteConvergenceRemarks. Chapter 3 has no unfinished non-disputed source
entries. Its four disputed printed originals remain excluded from verified counts.

Chapter 4 uses `Chapter04/build.ps1` and `Chapter04/build.sh`. The book imports
the chapter aggregate. The modules through InfiniteLimits cover the body
of the chapter. The same cascade builds ExercisesClosure,
ExercisesLines, ExercisesUniform, ExercisesReal, ExercisesRational,
ExercisesDistance, ExercisesConvex, ExercisesSums, and SourceDetails. The last
module checks additional source claims and the alternative proof for Exercise 11. The two disputed
implications of the printed 4.33 are tracked under EXTENDED-LIMIT-ISOLATED-POINT.

Chapter 5 uses `Chapter05/build.ps1` and `Chapter05/build.sh`. The book
imports the chapter aggregate. Derivative through VectorMeanValue cover
the chapter body. ExercisesMean, ExercisesLimit and ExercisesSecond
cover Exercises 1–12.
PowerThreshold through ExercisesConvexity cover Exercises 13–14. LandauBound
through SmoothZeroSets cover Exercises 15–21. FixedPoints, CubicIteration,
RootIteration, NewtonStep, NewtonConvergence and CubeRoot cover Exercises
22–25. InitialValues, DelayedSolutions and DifferentialSystems cover
Exercises 26–29. The two disputed originals stay inventoried even when
the chapter builds successfully.

Chapter 6 uses `Chapter06/build.ps1` and `Chapter06/build.sh`. Partitions,
DarbouxBounds, Refinement, DarbouxOrder and Criterion cover 6.1–6.7.
FinePartitions, MonotoneIntegrands, GapSubdivision, FiniteExceptions,
CommonJump and Composition cover 6.8–6.11 and the adjacent examples.
IntegralAlgebra, Subdivision, IntegralProducts, UnitStep, AtomicSeries,
DensityBounds, Density, Inertia, Transport and Primitive cover 6.12–6.22.
VectorIntegral, VectorNorm, Curves and Length cover 6.23–6.27.

ExercisesZero through CantorIntegral cover Exercises 1–6. ImproperZero,
IntegralTest and ImproperParts cover 7–9. Holder, ComplexHolder,
ImproperHolder, QuadraticNorm and Approximation cover 10–12.

Oscillation, Fresnel, PhaseLimits and ExponentialWindow cover Exercises
13–14. Uncertainty, Zeta and StieltjesParts cover 15–17. Circles,
InfiniteLength and Reparametrization cover 18–19.

Chapter 7 uses `Chapter07/build.ps1` and `Chapter07/build.sh`. Pointwise,
Spikes, Uniform and Continuity cover 7.1–7.15.

Integration, DerivativeLimit and TriangleWave cover 7.16–7.18. Selection,
Sines, MovingPeak and Ascoli cover 7.19–7.25. Polynomials, Kernel,
Convolution, Algebras, PolynomialAlgebra, RealStone and ComplexStone
cover 7.26–7.33.

Operations through Families cover Exercises 1–19 in chapter import order.
Moments, CirclePolynomials, Quadratic, AbsoluteIteration and Distance
cover Exercises 20–24.
Euler, EulerLimit, GridResidual and Peano cover the polygon estimates,
scalar residual and scalar and vector existence theorems of Exercises 25–26.

Chapter 8 uses the same chapter scripts. Powers, Higher, Abel and Recenter
cover 8.1–8.5. Exponential covers equations (25)–(35).
Logarithms, Trigonometry and Roots cover 8.6–8.8. Modes and
TrigPolynomials cover Definition 8.9 and equations (59)–(63).
Projection, IntervalModes, RealModes, PartialEnergy and DirichletKernel
cover 8.10–8.13.

The modules LocalFourier, Density, Parseval, Gamma, Beta and Gaussian cover 8.14–8.21.

Correction, Rescaling and Stirling cover 8.22.

Exercises01, Exercises02, Exercises04, Exercises05, Exercises06, Exercises09 and Exercises10 cover the first ten exercises.

Exercises11, Pulse, SincSteps, PulseConsequences, Sawtooth and Quadratic cover Exercises 11–14.

Fejer and FejerLimit cover Exercises 15 and 16.

Jump, MonotoneFourier, TrigSigns, Rotation and LogPolygon cover Exercises 17–20.

SincGrowth, Lebesgue and Newton cover Exercises 21–22.

Index, Stability, ApproxIndex, Degree, Disk, Ratio and Mass cover Exercises 23–31.

## Chapter 9

Spaces, Dimension, Operators, OperatorNorm and Inversion cover 9.1–9.8.

Matrices, MatrixNorm, Differential, Chain, Partials, PartialExamples, Gradient and ConvexBound cover 9.9–9.19.

PartialStep, PartialSum, Contraction, LocalInverse, InverseBall, Blocks, Implicit, PlaneImplicit and Five cover 9.20–9.29.

FivePartials, Projections, RankChange, RankFiber, RankGraph and Rank cover the six coordinate derivatives, 9.30–9.32 and the determinant introduction.

TupleSign and Determinants cover 9.33–9.38. Rectangle, Mixed, Parameter, SmoothSlices, CosineError, Gaussian and GaussianError cover 9.39–9.43.

Exercises01, Exercise06, Exercise07 and Exercises08 cover Chapter 9 Exercises 1–11.

Torus and TorusCritical cover Exercise 12. UnitCurve covers Exercise 13.

Cubic, CubicCurve, LineMinimum and Oscillating cover Exercises 14–16.

Polar, Square and ImplicitExercises cover Chapter 9 Exercises 17–20.

LevelGraph, CubicLevel, CubicGraphs, MixedLevel and MixedGraphs treat 21–22. ImplicitExp, DoubleAngle, SectionProjection and Unequal treat 23–27.

Pulse, Higher, TaylorTuples, TaylorSegment, Multiplicity, TaylorGrouped and Degenerate complete the Chapter 9 exercise review.

Chapter10 uses Cells, CellBounds, Separated and CellMeasure through Definition 10.3.

Simplex, Cutoff, SimplexApprox and Primitive cover 10.4–10.5.

Flips, Pivot, Columns, Factorization and Cover cover 10.6–10.8.

Variables and LocalChange cover 10.9 and the convention preceding 10.10.

Forms, LineForms, ProductForm, Ellipse, DiskVolume, Spherical and BallForm cover 10.10–10.12.

FormAlgebra and Alternation cover 10.13.

BasicForms covers 10.14.

TestSurface covers 10.15 and the definition in (52).

BasicWedge, Wedge, Differential, Rotation, Leibniz, Squared and Pullback cover 10.16–10.21.

PullbackProduct, PullbackHessian, PullbackDerivative, PullbackComposition, Transport and AffineSimplex cover 10.22 through formula (78).

Barycentric, OrientedMinor, Reorder, Chains, SmoothChains and PositiveBoundary cover orientation through the first part of 10.31.

Square and SphereSurface cover the triangulation in 10.31 and the sphere example 10.32.

SimplexFTC, StokesFaces and Stokes prove 10.33 for oriented C² chains.

SmoothDensity and Independence supply the omitted proof of 10.31.

Closed, Detection and Exact cover 10.34–10.35.

Angular, Flux, SphereFlux and FluxObstruction cover 10.36–10.37.

Section, Fibers, IntegralC1 and Vertical prove Theorem 10.38.

Directions, RadialAverage, Contraction, Poincare and Filtration cover 10.39. ExactTransport covers 10.40. Staircase and CellChain cover 10.41.

VectorFields, Divergence and Curl handle vector identities. VolumeElement and Green cover 10.44–10.45. AreaElement, SolidTorus, TubeVolume and TubeSurface cover 10.46–10.47.

VectorIntegral and VectorStokes cover 10.48–51. CompactOrder and DyadicSum cover Exercises 1–2.

Normalized, PolarFactors, SmoothCover and Parallelogram cover Chapter 10 Exercises 3–8.

PolarChange, PolarGaussian and StripBeta cover Exercises 9–11.

CubeSimplex, CubeJacobian and SimplexMoment cover Exercises 12–13. Source inventory now extends through the last Chapter 10 exercise.

GradedSwap, BoundarySquared, SquareFaces, CubeFaces and FormsParts cover Exercises 14–20.

AngularIndex, AngularHomotopy, AngularCharts and AngularLift cover 21. SolidAngle, AnglePotential and RadialPullback cover 22. RadialForms introduces 23.

RadialDerivative, RadialPrimitive, RecursivePrimitive, RadialCycle, RadialObstruction and RadialScale develop Exercise 23.

SegmentPotential, Road, Periods and Slit cover Exercises 24–26.

BoxIntegral, BoxFlux, BoxRadial, Annulus and SectionNormal cover Exercises 27–30.

GreenFields, GreenIdentities, Maximum and PlaneGreen develop Exercise 31.

Mobius, Spiral and MobiusEdge complete the exercise sequence through 32. PowerShell and Bash cascades both passed for the full Rudin tree through Chapter 10.

Chapter11 adds SetFunctions, SetSeries and SetAdditivity through Theorem 11.3.

Intervals, BoxRing, Elementary, RegularContent and Stieltjes prove the interval, volume and regularity results of 11.4–11.6.

Outer, MeasureDistance, SetLimits, Splitting, Approximation and Extension prove the extension theorem.

OpenBoxes, OuterRegular, Borel and MeasureSpaces cover the volume identification, Remarks 11.11 and measure spaces through Example 11.14.

Thresholds, Vitali and Simple cover 11.15–11.20 and the unnumbered composition counterexample.

Lebesgue, Bounds, Indefinite, Convergence and Domination cover 11.21–11.32 including the bounded convergence corollary.

DarbouxSteps, Envelopes, Criterion, Pointwise and Fundamental prove the comparison results through 11.33. ComplexIntegral and Square cover the extension to complex functions and 11.34–37.

Density, Orthonormal, Parseval, Complete, Representatives and Coordinates cover 11.38 through 11.45 and the Hilbert coordinate correspondence.

The final Chapter 11 exercise modules in import order are `Exercises01`, `Spreading`, `StieltjesCriterion`, `Exercises10`, `SeparatedSines`, `Endpoint`, `Moments`, `SineLimits` and `Equality`. The chapter, book and author targets include all nine.

Chapter 10 also imports `Regularity` for the curl difference rule and the equivalent condition for 10.43(b′). Both declarations count as supporting results.

The build includes Chapter 2 `GapContainment`, Chapter 3 `MaximumBound` and Chapter 10 `PlanarObstruction`. [Review decisions](RESOLUTIONS.md) distinguish proof of a source item from evidence about a disputed claim. The original-statement completion check still requires every source item to be verified.

Chapter 10 `StripEstimate` proves the finite inequalities used in the [regularity argument](RegularityArgument.md). The averaging, profile, gluing, reduction, weight, bridge, change of density, cutoff, wave and iteration modules supply the analytic construction. `StripConclusion` proves the global counterexample and negates the printed implication.
