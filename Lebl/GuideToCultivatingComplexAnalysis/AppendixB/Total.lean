import Lebl.BasicAnalysis2.Chapter08.Bounds
import Lebl.BasicAnalysis2.Chapter08.Convex
import Lebl.BasicAnalysis2.Chapter09.Paths

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis2.Chapter08 Set Filter
open scoped Topology ENNReal Matrix

abbrev p280_l05 := @p020_l27
abbrev EuclideanCoordinateLength := @p280_l05
abbrev p280_l10 := @definition_8_2_3
abbrev UnitSphereSupremum := @p280_l10
abbrev p280_l14 := @p021_l54
abbrev SupremumForBoundedOperators := @p280_l14
abbrev exercise_B_3_1_a := @proposition_8_2_4
abbrev FiniteDimensionalNormBound := @exercise_B_3_1_a

theorem exercise_B_3_1_b {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →ₗ[ℝ] W) (x : V) :
    ‖A x‖ₑ ≤ ExtendedOperatorNorm A * ‖x‖ₑ := by
  by_cases h : x = 0
  · simp [h]
  have k : ENNReal.ofReal (‖A x‖/‖x‖) ≤ ExtendedOperatorNorm A := by
    rw [p021_l45]
    exact le_iSup₂_of_le x h le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (show 0 ≤ ‖x‖ₑ from bot_le))
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
abbrev EvaluationEvenForUnboundedOperators := @exercise_B_3_1_b

theorem exercise_B_3_1_c :
    ‖op !![1,0;0,2] (plane 1 0)‖ < ‖op !![1,0;0,2]‖ * ‖plane 1 0‖ := by
  have e : op !![1,0;0,2] (plane 1 0) = plane 1 0 := by
    ext i; fin_cases i <;> simp [p025_l44,Fin.sum_univ_two,plane]
  rw [e,exercise_8_2_5_a]
  have p : 0 < ‖plane 1 0‖ :=
    norm_pos_iff.mpr fun h => by simpa [plane] using congrArg (fun z : E 2 => z 0) h
  linarith
abbrev StrictBoundOnHorizontalAxis := exercise_B_3_1_c

theorem exercise_B_3_1_d {n : ℕ} (v : E n) :
    ‖innerSL ℝ v‖ = ‖v‖ ∧ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ = ‖v‖ :=
  ⟨exercise_8_2_6_b v,exercise_8_2_6_a v⟩
abbrev SingleRowAndColumn := @exercise_B_3_1_d

abbrev p280_l26 := @p035_l08
abbrev ScalarIncrementCriterion := @p280_l26

theorem p280_l44 {f : ℝ → ℝ} {a x : ℝ} :
    HasDerivAt f a x ↔ Tendsto (fun h => |f (x+h)-f x-a*h|/|h|) (𝓝 0) (𝓝 0) := by
  rw [hasDerivAt_iff_hasFDerivAt,definition_8_3_1]
  simp [Real.norm_eq_abs,mul_comm]
abbrev ScalarLinearizationRemainder := @p280_l44

abbrev definition_B_3_1 := @definition_8_3_1
abbrev TotalDerivativeByIncrements := @definition_B_3_1
abbrev p280_l58 := @DifferentiableOn
abbrev DifferentiabilityThroughoutAnOpenSet := @p280_l58
abbrev proposition_B_3_2 := @proposition_8_3_2
abbrev UniqueLinearization := @proposition_B_3_2
abbrev p281_l35 := @p022_l03
abbrev ZeroOnTheSphere := @p281_l35
abbrev example_B_3_3 := @example_8_3_3
abbrev LinearSelfDerivative := @example_B_3_3
abbrev example_B_3_4 := example_8_3_4
abbrev PairWithQuadraticRemainder := example_B_3_4
abbrev proposition_B_3_5 := @proposition_8_3_5
abbrev LinearizationImpliesContinuity := @proposition_B_3_5
abbrev proposition_B_3_6 := @proposition_8_3_6
abbrev AdditionAndScaling := @proposition_B_3_6

theorem p282_l89 {n m k : ℕ} (A : E n →L[ℝ] E m) (B : E m →L[ℝ] E k) (x : E n) :
    HasFDerivAt (B ∘ A) (B.comp A) x := (B.comp A).hasFDerivAt
abbrev CompositeOfLinearMaps := @p282_l89

abbrev theorem_B_3_7 := @theorem_8_3_7
abbrev ChainRuleForRealMaps := @theorem_B_3_7
abbrev p283_l63 := @Lebl.BasicAnalysis2.Chapter09.vectorWithin
abbrev CoordinateVelocities := @p283_l63
abbrev p283_l65 := @p041_l03
abbrev LinearMapFromVelocity := @p283_l65
abbrev p283_l66 := @exercise_8_2_6_a
abbrev SpeedAsOperatorNorm := @p283_l66
abbrev lemma_B_3_8_counterexample := lemma_8_4_1_counterexample
abbrev EmptyInteriorAtCoincidentEndpoints := lemma_B_3_8_counterexample
abbrev lemma_B_3_8_corrected := @lemma_8_4_1_corrected
abbrev VectorMeanValueBound := @lemma_B_3_8_corrected
abbrev p284_l08 := @p016_l52
abbrev ConvexBySegments := @p284_l08
abbrev proposition_B_3_9 := @proposition_8_4_2
abbrev ConvexDomainDerivativeBound := @proposition_B_3_9
abbrev corollary_B_3_10 := @corollary_8_4_4
abbrev VanishingDerivativeOnConnectedOpenSet := @corollary_B_3_10
abbrev exercise_B_3_2_a := exercise_8_3_3_a
abbrev DiscardTheMixedTerm := exercise_B_3_2_a
abbrev exercise_B_3_2_b := exercise_8_3_3_b
abbrev TenthOrderRemainder := exercise_B_3_2_b
abbrev exercise_B_3_2_c := exercise_8_3_3_c
abbrev LinearPartsOfTwoSquares := exercise_B_3_2_c
abbrev exercise_B_3_3 := exercise_8_3_13
abbrev DifferentiableShear := exercise_B_3_3
abbrev exercise_B_3_4 := @exercise_8_4_8
abbrev EqualDerivativesAndOneValue := @exercise_B_3_4

theorem proposition_B_3_11 {n m : ℕ} {f : E n → E m} {p : E n}
    (h : DifferentiableAt ℝ f p) :
    (∀ i j, HasPartial (fun x => f x i) (fderiv ℝ f p (axis j) i) p j) ∧
    op (Matrix.of fun i j => part (fun z => f z i) p j) = fderiv ℝ f p :=
  ⟨proposition_8_3_9 h.hasFDerivAt,p042_l74 h⟩
abbrev PartialDerivativesAndTheirMatrix := @proposition_B_3_11
abbrev p285_l74 := @p040_l11
abbrev EvaluateByColumns := @p285_l74
abbrev p285_l85 := @axis
abbrev CoordinateUnitVector := @p285_l85
abbrev p285_l87 := @HasFDerivAt.hasLineDerivAt
abbrev RestrictToCoordinateLines := @p285_l87

theorem p285_l121 {α : Type*} {l : Filter α} {m : ℕ} {f : α → E m} {v : E m} :
    Tendsto f l (𝓝 v) ↔ ∀ i, Tendsto (fun x => f x i) l (𝓝 (v i)) := by
  refine ⟨fun t i => ((coord i).continuous.tendsto _).comp t,fun t => ?_⟩
  exact ((PiLp.continuous_toLp 2 _).tendsto (fun i => v i)).comp (tendsto_pi_nhds.mpr t)
abbrev LimitsByComponents := @p285_l121

theorem p285_l134 : (∀ i, ∃ a, HasPartial ratio a 0 i) ∧ ¬DifferentiableAt ℝ ratio 0 :=
  ⟨exercise_8_3_5_a 0,exercise_8_3_5_b.2⟩
abbrev AxisLimitsInsufficient := p285_l134

def definition_B_3_12 {n m : ℕ} (f : E n → E m) (U : Set (E n)) :=
  ∀ i, GoodPartials (fun x => f x i) U
abbrev ContinuousComponentPartials := @definition_B_3_12

theorem proposition_B_3_13 {n m : ℕ} {U : Set (E n)} (o : IsOpen U) {f : E n → E m}
    (h : definition_B_3_12 f U) : DifferentiableOn ℝ f U :=
  ((proposition_8_4_6 o).mpr h).differentiableOn one_ne_zero
abbrev ContinuousPartialsSuffice := @proposition_B_3_13

theorem p286_l145 {n m : ℕ} {U : Set (E n)} (o : IsOpen U) {f : E n → E m} :
    definition_B_3_12 f U ↔ DifferentiableOn ℝ f U ∧ ContinuousOn (fderiv ℝ f) U :=
  (proposition_8_4_6 o).symm.trans (definition_8_4_5 o)
abbrev EquivalentContinuousDerivativeCriteria := @p286_l145

abbrev exercise_B_3_5 := @exercise_8_4_9
abbrev OneInputVectorOutput := @exercise_B_3_5
abbrev exercise_B_3_6_a := exercise_8_3_5_a
abbrev MixedRatioAxisDerivatives := exercise_B_3_6_a
abbrev exercise_B_3_6_b := exercise_8_3_5_b
abbrev MixedRatioDiagonalJump := exercise_B_3_6_b
abbrev exercise_B_3_6_c := exercise_8_4_2
abbrev BothRatioPartialsDiscontinuous := exercise_B_3_6_c
abbrev exercise_B_3_7 := exercise_8_4_1
abbrev OscillatoryRadialDerivative := exercise_B_3_7

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
