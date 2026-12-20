import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Total
import Lebl.BasicAnalysis1.Chapter07.FixedExamples
import Lebl.BasicAnalysis2.Chapter08.Parametrization
import Lebl.BasicAnalysis2.Chapter08.Polar
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis1.Chapter07 hiding E
open Lebl.BasicAnalysis2.Chapter08
open Set Metric Function
open scoped NNReal Matrix

abbrev definition_B_3_14 := @definition_7_6_1
abbrev StrictLipschitzConstant := @definition_B_3_14
abbrev p288_l14 := @p296_l21
abbrev FixedPointEquation := @p288_l14
abbrev theorem_B_3_15 := @theorem_7_6_2
abbrev CompleteSpaceContractionPrinciple := @theorem_B_3_15
abbrev p288_l18 := @p296_l28
abbrev GeometricIterationBounds := @p288_l18
abbrev p288_l45 := @p297_l03
abbrev ContractionsAreUniformlyContinuous := @p288_l45
abbrev p288_l53 := @p297_l17
abbrev IterateFromAnyInitialPoint := @p288_l53
abbrev exercise_B_3_8_a := exercise_7_6_6_a
abbrev MissingFixedEndpoint := exercise_B_3_8_a
abbrev exercise_B_3_8_b := exercise_7_6_6_b
abbrev FixedPointFreeTranslation := exercise_B_3_8_b
abbrev exercise_B_3_9_a := exercise_7_6_9_a
abbrev NewtonStepPreservesTheRay := exercise_B_3_9_a
abbrev exercise_B_3_9_b := exercise_7_6_9_b
abbrev NewtonStepContracts := exercise_B_3_9_b
abbrev exercise_B_3_9_c := exercise_7_6_9_c
abbrev NewtonFixedPointAndLimit := exercise_B_3_9_c

abbrev theorem_B_3_16 := @theorem_8_5_1
abbrev InverseChartsAndDifferentials := @theorem_B_3_16
abbrev p289_l25 := @p051_l11
abbrev DifferentialDeterminantCriterion := @p289_l25
abbrev p290_l03 := @p052_l03
abbrev CorrectThroughTheInitialDerivative := @p290_l03

variable {n : ℕ} {V : Set (E n)} {f : E n → E n} (A : E n ≃L[ℝ] E n)

def update (y z : E n) := z + A.symm (y - f z)

theorem p290_l13 (cv : Convex ℝ V) (d : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (b : ∀ z ∈ V, ‖A.symm.toContinuousLinearMap‖ * ‖A.toContinuousLinearMap-fderiv ℝ f z‖ < 1/2)
    (y : E n) :
    (∀ z ∈ V, ‖fderiv ℝ (update (f := f) A y) z‖ < 1/2) ∧
    ∀ z ∈ V, ∀ w ∈ V, ‖update (f := f) A y z - update (f := f) A y w‖ ≤ (1/2)*‖z-w‖ := by
  have r (z) (hz : z ∈ V) := (p290_l03 (d z hz).hasFDerivAt A y).2
  have e (z) (hz : z ∈ V) : ‖fderiv ℝ (update (f := f) A y) z‖ < 1/2 := by
    unfold update
    rw [(r z hz).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (b z hz)
  exact ⟨e,fun z hz w hw => proposition_B_3_9 cv (fun x hx => (r x hx).differentiableAt)
    (fun x hx => (e x hx).le) hz hw⟩
abbrev CorrectionIsHalfLipschitz := @p290_l13

theorem p290_l19 (b : ∀ y z, z ∈ V → ∀ w ∈ V,
    ‖update (f := f) A y z - update (f := f) A y w‖ ≤ (1/2)*‖z-w‖) : InjOn f V := by
  intro z hz w hw eq
  have h := b (f w) z hz w hw
  simp only [update,eq,sub_self,map_zero,add_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-w)]))
abbrev UniquenessWithoutInvariance := @p290_l19

theorem p290_l25 {z y : E n} {r : ℝ} (hr : 0 < r) (sub : closedBall z r ⊆ V)
    (near : ‖A.symm.toContinuousLinearMap‖ * ‖y - f z‖ < r/2)
    (b : ∀ v ∈ V, ∀ w ∈ V,
      ‖update (f := f) A y v - update (f := f) A y w‖ ≤ (1/2)*‖v-w‖) :
    MapsTo (update (f := f) A y) (closedBall z r) (ball z r) ∧ y ∈ f '' V := by
  let g := update (f := f) A y
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have small : dist (g z) z < r/2 := by
    rw [dist_eq_norm]
    simp only [g,update,add_sub_cancel_left]
    exact (A.symm.toContinuousLinearMap.le_opNorm _).trans_lt near
  have maps : MapsTo g (closedBall z r) (ball z r) := by
    intro v hv
    apply lt_of_le_of_lt (dist_triangle (g v) (g z) z)
    have q : dist (g v) (g z) ≤ (1/2)*dist v z := by
      simpa only [dist_eq_norm] using b v (sub hv) z (sub hz)
    linarith [mem_closedBall.mp hv]
  refine ⟨maps,?_⟩
  have self : MapsTo g (closedBall z r) (closedBall z r) :=
    fun _ hv => ball_subset_closedBall (maps hv)
  have k : ContractingWith (1/2 : ℝ≥0) (self.restrict g _ _) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
    change dist (g u.val) (g v.val) ≤ (↑(1/2 : ℝ≥0) : ℝ) * dist u.val v.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      b _ (sub u.property) _ (sub v.property)
  obtain ⟨u,hu,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    self k hz (edist_ne_top _ _)
  refine ⟨u,sub hu,?_⟩
  simp [IsFixedPt,g,update] at e
  exact (A.symm.injective (sub_eq_zero.mp e)).symm
abbrev ClosedBallGivesNearbyPreimages := @p290_l25

abbrev p291_l14 := @p053_l17
abbrev ControlTheInverseIncrement := @p291_l14

theorem p291_l53 (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) :
    M⁻¹ = M.det⁻¹ • M.adjugate ∧ ContinuousAt Inv.inv M := by
  refine ⟨by rw [Matrix.inv_def,Ring.inverse_eq_inv],continuousAt_matrix_inv M ?_⟩
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h
abbrev AdjugateFormulaAndContinuity := @p291_l53

abbrev example_B_3_17 := example_8_5_4
abbrev TwoPreimagesOfEachNonzeroSquare := example_B_3_17
abbrev p292_l09 := p054_l41
abbrev OpenCubicWithSingularDerivative := p292_l09

theorem exercise_B_3_10_a (T : E n →L[ℝ] E n) (h : ‖1-T‖ < 1) : IsUnit T := by
  simpa only [Units.val_oneSub,sub_sub_self] using (Units.oneSub (1-T) h).isUnit
abbrev InvertibleNearIdentity := @exercise_B_3_10_a
abbrev exercise_B_3_10_b := @proposition_8_2_6_i
abbrev PerturbByLessThanReciprocalInverseNorm := @exercise_B_3_10_b
abbrev exercise_B_3_11_a := exercise_8_5_2_a
abbrev ShearIsBijective := exercise_B_3_11_a
abbrev exercise_B_3_11_b := exercise_8_5_2_b
abbrev ShearLinearization := exercise_B_3_11_b

theorem exercise_B_3_11_c (h : ℝ → ℝ) (c : ContDiff ℝ 1 h) (z : E 2) :
    let B := op !![1,0;-deriv h (z 0),1]
    (fderiv ℝ (shear h) z).IsInvertible ∧ LeftInverse B (fderiv ℝ (shear h) z) ∧
      RightInverse B (fderiv ℝ (shear h) z) := by
  dsimp only
  rw [(exercise_B_3_11_b h c z).fderiv]
  exact ⟨opRegular _ (by simp [Matrix.det_fin_two]),exercise_8_5_2_c _⟩
abbrev TwoSidedInverseOfShearDerivative := exercise_B_3_11_c
abbrev exercise_B_3_12_a := exercise_8_5_7_a
abbrev RippleDifferentiability := exercise_B_3_12_a
abbrev exercise_B_3_12_b := exercise_8_5_7_b
abbrev RippleRegularAtZero := exercise_B_3_12_b
abbrev exercise_B_3_12_c := exercise_8_5_7_c
abbrev RippleNotLocallyInjective := exercise_B_3_12_c
abbrev exercise_B_3_12_d := exercise_8_5_7_d
abbrev RippleFailsContinuousDifferentiability := exercise_B_3_12_d
abbrev exercise_B_3_13_a := exercise_8_5_8_a
abbrev SmoothSignedPolarMap := exercise_B_3_13_a
abbrev exercise_B_3_13_b := exercise_8_5_8_b
abbrev PolarMatrixAtZeroRadius := exercise_B_3_13_b
abbrev exercise_B_3_13_c := @exercise_8_5_8_c
abbrev LocalPolarInverseAwayFromZeroRadius := @exercise_B_3_13_c
abbrev exercise_B_3_13_d := exercise_8_5_8_d
abbrev PolarSurjectionWithInfiniteFibres := exercise_B_3_13_d
abbrev exercise_B_3_13_e := exercise_8_5_8_f
abbrev UniquePositiveRadiusAndHalfOpenAngle := exercise_B_3_13_e

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
