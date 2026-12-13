import Bruckner.ElementaryRealAnalysis.Chapter12.VectorChainArea
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exercises 12.8.11–12. For each part (a), compute the linear terms
directly from the coordinate increments, including those of the expanded
composite. Part (b) instead multiplies the two Jacobians. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Asymptotics Real MeasureTheory
open scoped Matrix Topology ENNReal

variable {n m : ℕ}

private theorem vcCoordinate (x : Rn n) (i : Fin n) :
    HasFDerivAt (fun y : Rn n => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (isLittleO_zero _ _).congr_left fun h => ?_
  change 0 = x i + h i - x i - h i
  ring

private theorem vcProjection (x : Rn n) (i : Fin n) :
    (EuclideanSpace.proj (𝕜 := ℝ) i) x = x i := rfl

private theorem vcLift (x : Rn n) (i : Fin n) {u : ℝ → ℝ} {a : ℝ}
    (hu : HasDerivAt u a (x i)) :
    HasFDerivAt (fun y : Rn n => u (y i)) (a • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  let P : Rn n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
  have he := (hasDerivAt_iff_isLittleO_nhds_zero.mp hu).comp_tendsto ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply (he.trans_isBigO (P.isBigO_id _)).congr_left
  intro h
  change u (x i + h i) - u (x i) - h i * a = u (x i + h i) - u (x i) - a * h i
  rw [mul_comm]

/-- The only additional error in a product is the product of the two
increments: one tends to zero and the other is bounded by a multiple
of the norm of the step. -/
private theorem vcProduct {u v : Rn n → ℝ} {U V : Rn n →L[ℝ] ℝ} {x : Rn n}
    (hu : HasFDerivAt u U x) (hv : HasFDerivAt v V x) :
    HasFDerivAt (fun z => u z * v z) (v x • U + u x • V) x := by
  have ht : Tendsto (fun h : Rn n => x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_id (α := Rn n) (x := 𝓝 0)).const_add x
  have hu₀ : Tendsto (fun h => u (x + h) - u x) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (hu.continuousAt.tendsto.comp ht).sub_const (u x)
  have hv₁ : (fun h => v (x + h) - v x) =O[𝓝 0] fun h => ‖h‖ := by
    simpa [Function.comp_def] using (hv.isBigO_sub.comp_tendsto ht).norm_right
  have huv : (fun h => (u (x + h) - u x) * (v (x + h) - v x)) =o[𝓝 0] fun h => h := by
    apply IsLittleO.of_norm_right
    simpa only [one_mul] using ((isLittleO_one_iff ℝ).mpr hu₀).mul_isBigO hv₁
  have hu' := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hu).const_mul_left (v x)
  have hv' := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hv).const_mul_left (u x)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply ((hu'.add hv').add huv).congr_left
  intro h
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem vcSquare {u : Rn n → ℝ} {U : Rn n →L[ℝ] ℝ} {x : Rn n}
    (hu : HasFDerivAt u U x) :
    HasFDerivAt (fun z => u z ^ 2) (u x • U + u x • U) x := by
  simpa only [sq] using vcProduct hu hu

private theorem vcRows {f : Rn n → Rn m} {x : Rn n} {M : Matrix (Fin m) (Fin n) ℝ}
    (hd : ∀ i, ∃ L : Rn n →L[ℝ] ℝ, HasFDerivAt (fun z => f z i) L x ∧
      ∀ h : Rn n, L h = ∑ j, M i j * h j) :
    HasFDerivAt f (Matrix.toEuclideanLin M).toContinuousLinearMap x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  obtain ⟨L, hL, hrow⟩ := hd i
  exact hL.congr_fderiv (ContinuousLinearMap.ext (fun h => hrow h))

private theorem vcMatrix {f : Rn n → Rn m} {x : Rn n} {M : Matrix (Fin m) (Fin n) ℝ}
    (hf : HasFDerivAt f (Matrix.toEuclideanLin M).toContinuousLinearMap x) :
    Jacobian f x = M := by
  ext i j
  rw [jacobian_apply_axis hf.differentiableAt, hf.fderiv]
  change (∑ k, M i k * Axis j k) = M i j
  simp [Axis, p713_l04, EuclideanSpace.single_apply]

abbrev p812_l03 (z : Rn 2) : Rn 2 := !₂[z 0 * cos (z 1), z 0 * sin (z 1)]

abbrev ChainPolarCoordinates := p812_l03

abbrev p812_l04 (w : Rn 2) : Rn 2 := !₂[w 0 - w 1, w 0 + w 1]

abbrev ChainDifferenceAndSum := p812_l04

abbrev PolarJacobianAt (z : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (z 1), -z 0 * sin (z 1); sin (z 1), z 0 * cos (z 1)]

abbrev DifferenceAndSumJacobian : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

abbrev PolarCompositeJacobianAt (z : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (z 1) - sin (z 1), -z 0 * (sin (z 1) + cos (z 1));
     cos (z 1) + sin (z 1), z 0 * (cos (z 1) - sin (z 1))]

theorem exercise_12_8_11_a (z w : Rn 2) :
    HasFDerivAt ChainPolarCoordinates (Matrix.toEuclideanLin (PolarJacobianAt z)).toContinuousLinearMap z ∧
    HasFDerivAt ChainDifferenceAndSum (Matrix.toEuclideanLin DifferenceAndSumJacobian).toContinuousLinearMap w ∧
    HasFDerivAt (ChainDifferenceAndSum ∘ ChainPolarCoordinates)
      (Matrix.toEuclideanLin (PolarCompositeJacobianAt z)).toContinuousLinearMap z := by
  have dr := vcCoordinate z 0
  have dx := vcProduct dr (vcLift z 1 (Real.hasDerivAt_cos (z 1)))
  have dy := vcProduct dr (vcLift z 1 (Real.hasDerivAt_sin (z 1)))
  have dX := vcCoordinate w 0
  have dY := vcCoordinate w 1
  refine ⟨vcRows ?_, vcRows ?_, vcRows ?_⟩
  · intro i
    fin_cases i
    · refine ⟨_, dx, fun h => ?_⟩
      simp [PolarJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring
    · refine ⟨_, dy, fun h => ?_⟩
      simp [PolarJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring
  · intro i
    fin_cases i
    · refine ⟨_, dX.sub dY, fun h => ?_⟩
      simp [DifferenceAndSumJacobian, Fin.sum_univ_two, vcProjection] <;> ring
    · refine ⟨_, dX.add dY, fun h => ?_⟩
      simp [DifferenceAndSumJacobian, Fin.sum_univ_two, vcProjection] <;> ring
  · intro i
    fin_cases i
    · refine ⟨_, dx.sub dy, fun h => ?_⟩
      simp [PolarCompositeJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring
    · refine ⟨_, dx.add dy, fun h => ?_⟩
      simp [PolarCompositeJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring

abbrev DirectPolarDifferenceAndSumDerivatives := exercise_12_8_11_a

theorem exercise_12_8_11_b (z : Rn 2) :
    Jacobian (ChainDifferenceAndSum ∘ ChainPolarCoordinates) z =
      DifferenceAndSumJacobian * PolarJacobianAt z ∧
    DifferenceAndSumJacobian * PolarJacobianAt z = PolarCompositeJacobianAt z := by
  obtain ⟨hf, hg, _⟩ := exercise_12_8_11_a z (ChainPolarCoordinates z)
  refine ⟨by rw [p806_l66 hf.differentiableAt hg.differentiableAt, vcMatrix hf, vcMatrix hg], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, DifferenceAndSumJacobian, PolarJacobianAt,
      PolarCompositeJacobianAt] <;> ring

abbrev MultiplyThePolarAndDifferenceSumJacobians := exercise_12_8_11_b

/-- The last two points printed for `g` coincide. The composite factor
is given as well, separately from the three requested factors. -/
theorem exercise_12_8_11_c :
    ChainPolarCoordinates !₂[2, 0] = !₂[2, 0] ∧
    (Jacobian ChainPolarCoordinates !₂[2, 0]).det = 2 ∧
    (Jacobian ChainDifferenceAndSum (ChainPolarCoordinates !₂[2, 0])).det = 2 ∧
    (Jacobian ChainDifferenceAndSum !₂[2, 0]).det = 2 ∧
    (Jacobian (ChainDifferenceAndSum ∘ ChainPolarCoordinates) !₂[2, 0]).det = 4 := by
  have hp : ChainPolarCoordinates !₂[2, 0] = !₂[2, 0] := by
    simp [ChainPolarCoordinates, p812_l03, PiLp.toLp_apply]
  obtain ⟨hf, hg, hgf⟩ := exercise_12_8_11_a !₂[2, 0] !₂[2, 0]
  rw [hp, vcMatrix hf, vcMatrix hg, vcMatrix hgf]
  norm_num [PolarJacobianAt, DifferenceAndSumJacobian, PolarCompositeJacobianAt,
    Matrix.det_fin_two, PiLp.toLp_apply]

abbrev PolarAndDifferenceSumMagnificationsAtTwoZero := exercise_12_8_11_c

theorem exercise_12_8_11_c_area {ι : Type*} {l : Filter ι} {J : ι → Set (Rn 2)}
    (hJ : ∀ U ∈ 𝓝 (!₂[2, 0] : Rn 2), ∀ᶠ i in l, J i ⊆ U)
    (hvol : ∀ᶠ i in l, volume (J i) ≠ 0 ∧ volume (J i) ≠ ∞) :
    Tendsto (fun i => volume (ChainPolarCoordinates '' J i) / volume (J i)) l (𝓝 2) ∧
    Tendsto (fun i => volume (ChainDifferenceAndSum '' J i) / volume (J i)) l (𝓝 2) := by
  have h₀ : ContDiffAt ℝ 1 (fun z : Rn 2 => z 0) !₂[2, 0] := contDiffAt_piLp_apply 2
  have h₁ : ContDiffAt ℝ 1 (fun z : Rn 2 => z 1) !₂[2, 0] := contDiffAt_piLp_apply 2
  have hf : ContDiffAt ℝ 1 ChainPolarCoordinates !₂[2, 0] := by
    refine (contDiffAt_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact h₀.mul h₁.cos
    · exact h₀.mul h₁.sin
  have hg : ContDiffAt ℝ 1 ChainDifferenceAndSum !₂[2, 0] := by
    refine (contDiffAt_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact h₀.sub h₁
    · exact h₀.add h₁
  obtain ⟨_, hd, _, he, _⟩ := exercise_12_8_11_c
  constructor
  · simpa [hd] using p807_l61_corrected (hf.hasStrictFDerivAt one_ne_zero) hJ hvol
  · simpa [he] using p807_l61_corrected (hg.hasStrictFDerivAt one_ne_zero) hJ hvol

abbrev PolarMagnificationsAsActualAreaRatios := @exercise_12_8_11_c_area

abbrev p812_l13 (z : Rn 2) : Rn 3 := !₂[z 0 * exp (z 1), z 1 * exp (z 0), z 0]

abbrev ChainExponentialSurface := p812_l13

abbrev p812_l14 (w : Rn 3) : Rn 2 := !₂[w 1 ^ 2, w 0 + w 2]

abbrev ChainSquareAndSum := p812_l14

abbrev ExponentialSurfaceJacobianAt (z : Rn 2) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![exp (z 1), z 0 * exp (z 1); z 1 * exp (z 0), exp (z 0); 1, 0]

abbrev SquareAndSumJacobianAt (w : Rn 3) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, 2 * w 1, 0; 1, 0, 1]

abbrev ExponentialCompositeJacobianAt (z : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (z 1) ^ 2 * exp (2 * z 0), 2 * z 1 * exp (2 * z 0);
     exp (z 1) + 1, z 0 * exp (z 1)]

theorem exercise_12_8_12_a (z : Rn 2) (w : Rn 3) :
    HasFDerivAt ChainExponentialSurface
      (Matrix.toEuclideanLin (ExponentialSurfaceJacobianAt z)).toContinuousLinearMap z ∧
    HasFDerivAt ChainSquareAndSum
      (Matrix.toEuclideanLin (SquareAndSumJacobianAt w)).toContinuousLinearMap w ∧
    HasFDerivAt (ChainSquareAndSum ∘ ChainExponentialSurface)
      (Matrix.toEuclideanLin (ExponentialCompositeJacobianAt z)).toContinuousLinearMap z := by
  have dr := vcCoordinate z 0
  have ds := vcCoordinate z 1
  have dx := vcProduct dr (vcLift z 1 (Real.hasDerivAt_exp (z 1)))
  have dy := vcProduct ds (vcLift z 0 (Real.hasDerivAt_exp (z 0)))
  have dX := vcCoordinate w 0
  have dY := vcCoordinate w 1
  have dZ := vcCoordinate w 2
  refine ⟨vcRows ?_, vcRows ?_, vcRows ?_⟩
  · intro i
    fin_cases i
    · refine ⟨_, dx, fun h => ?_⟩
      simp [ExponentialSurfaceJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring
    · refine ⟨_, dy, fun h => ?_⟩
      simp [ExponentialSurfaceJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring
    · refine ⟨_, dr, fun h => ?_⟩
      simp [ExponentialSurfaceJacobianAt, Fin.sum_univ_two, vcProjection]
  · intro i
    fin_cases i
    · refine ⟨_, vcSquare dY, fun h => ?_⟩
      simp [SquareAndSumJacobianAt, Fin.sum_univ_three, vcProjection, smul_eq_mul] <;> ring
    · refine ⟨_, dX.add dZ, fun h => ?_⟩
      simp [SquareAndSumJacobianAt, Fin.sum_univ_three, vcProjection] <;> ring
  · intro i
    fin_cases i
    · refine ⟨_, vcSquare dy, fun h => ?_⟩
      simp [ExponentialCompositeJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul,
        two_mul (z 0), Real.exp_add] <;> ring
    · refine ⟨_, dx.add dr, fun h => ?_⟩
      simp [ExponentialCompositeJacobianAt, Fin.sum_univ_two, vcProjection, smul_eq_mul] <;> ring

abbrev DirectExponentialSurfaceAndSquareSumDerivatives := exercise_12_8_12_a

theorem exercise_12_8_12_b (z : Rn 2) :
    Jacobian (ChainSquareAndSum ∘ ChainExponentialSurface) z =
      SquareAndSumJacobianAt (ChainExponentialSurface z) * ExponentialSurfaceJacobianAt z ∧
    SquareAndSumJacobianAt (ChainExponentialSurface z) * ExponentialSurfaceJacobianAt z =
      ExponentialCompositeJacobianAt z := by
  obtain ⟨hf, hg, _⟩ := exercise_12_8_12_a z (ChainExponentialSurface z)
  refine ⟨by rw [p806_l66 hf.differentiableAt hg.differentiableAt, vcMatrix hf, vcMatrix hg], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, SquareAndSumJacobianAt, ExponentialSurfaceJacobianAt,
      ExponentialCompositeJacobianAt, ChainExponentialSurface, p812_l13, PiLp.toLp_apply,
      two_mul (z 0), Real.exp_add] <;> ring

abbrev RectangularJacobianProductAgreesWithTheDirectCalculation := exercise_12_8_12_b

theorem exercise_12_8_12_c :
    Jacobian (ChainSquareAndSum ∘ ChainExponentialSurface) !₂[3, 4] =
      !![32 * exp 6, 8 * exp 6; exp 4 + 1, 3 * exp 4] := by
  obtain ⟨h₁, h₂⟩ := exercise_12_8_12_b !₂[3, 4]
  rw [h₁, h₂]
  norm_num [ExponentialCompositeJacobianAt, PiLp.toLp_apply]

abbrev ExponentialCompositeDerivativeAtThreeFour := exercise_12_8_12_c

end Bruckner.ElementaryRealAnalysis.Chapter12
