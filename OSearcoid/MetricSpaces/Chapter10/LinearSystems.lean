import OSearcoid.MetricSpaces.Chapter10.FixedPoints
import OSearcoid.MetricSpaces.Chapter10.Products
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter01 Chapter09 Filter Function Matrix
open scoped Topology
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)

theorem p199_l63 : (∃! x, A *ᵥ x = c) ↔ IsUnit A := by
  constructor
  · rintro ⟨z,solution,unique⟩
    apply mulVec_injective_iff_isUnit.mp
    intro x y same
    have shifted : A *ᵥ (z + (x-y)) = c := by
      rw [mulVec_add,mulVec_sub,same,sub_self,add_zero,solution]
    have equal := unique (z + (x-y)) shifted
    exact sub_eq_zero.mp (add_left_cancel (equal.trans (add_zero z).symm))
  intro invertible
  obtain ⟨x,solution⟩ := mulVec_surjective_iff_isUnit.mpr invertible c
  exact ⟨x,solution,fun y other => mulVec_injective_iff_isUnit.mpr invertible
    (other.trans solution.symm)⟩
abbrev UniqueSolutionForOneRightHandSideIsEquivalentToInvertibility := @p199_l63

theorem p199_l68 (invertible : IsUnit A) : A *ᵥ A⁻¹ *ᵥ c = c := by
  rw [mulVec_mulVec,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp invertible),one_mulVec]
abbrev TheInverseMatrixGivesTheSolution := @p199_l68

def correction (x : Fin n → ℝ) := x - A *ᵥ x + c

theorem p199_l70 (x : Fin n → ℝ) : correction A c x = x ↔ A *ᵥ x = c := by
  unfold correction
  constructor
  · intro fixed
    have same : x + (c - A *ᵥ x) = x + 0 := calc
      _ = x - A *ᵥ x + c := by abel
      _ = x + 0 := fixed.trans (add_zero x).symm
    exact (sub_eq_zero.mp (add_left_cancel same)).symm
  intro solves
  rw [solves,sub_add_cancel]
abbrev MatrixResidualIterationFixesExactlyTheSolutions := @p199_l70

theorem example_10_10_8 (metric : MetricSpace (Fin n → ℝ)) :
    letI := metric
    letI := metric.toPseudoMetricSpace.toUniformSpace
    letI := metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    CompleteSpace (Fin n → ℝ) → StrongContraction (correction A c) →
      (∃! z, A *ᵥ z = c) ∧
      ∀ x, Tendsto (fun m => (correction A c)^[m] x) atTop (𝓝 (A⁻¹ *ᵥ c)) := by
  letI := metric
  letI := metric.toPseudoMetricSpace.toUniformSpace
  letI := metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  intro complete strong
  letI : CompleteSpace (Fin n → ℝ) := complete
  obtain ⟨z,fixed,unique,limit⟩ := theorem_10_10_3 strong
  have only : ∃! z, A *ᵥ z = c :=
    ⟨z,(p199_l70 A c z).mp fixed,fun y solves => unique y ((p199_l70 A c y).mpr solves)⟩
  have inverse := unique _ ((p199_l70 A c _).mpr (p199_l68 A c ((p199_l63 A c).mp only)))
  rw [inverse]
  exact ⟨only,limit⟩
abbrev ContractiveMatrixCorrectionFindsTheUniqueSolutionFromAnyStart := @example_10_10_8

def columnFactor := ⨆ j, ∑ i, |(1-A) i j|
def rowFactor := ⨆ i, ∑ j, |(1-A) i j|
def squareFactor := Real.sqrt (∑ i, ∑ j, (1-A) i j ^ 2)

theorem differenceFormula (x y : Fin n → ℝ) (i : Fin n) :
    correction A c x i - correction A c y i = ∑ j, (1-A) i j * (x j-y j) := by
  change _ = ((1-A) *ᵥ (x-y)) i
  rw [sub_mulVec,one_mulVec,mulVec_sub]
  simp only [correction,Pi.add_apply,Pi.sub_apply]
  ring

theorem coordinateBound (x y : Fin n → ℝ) (i : Fin n) :
    dist (correction A c x i) (correction A c y i) ≤ ∑ j, |(1-A) i j| * dist (x j) (y j) := by
  rw [Real.dist_eq,differenceFormula]
  simpa only [Real.dist_eq,abs_mul] using
    (Finset.abs_sum_le_sum_abs (fun j => (1-A) i j * (x j-y j)) Finset.univ)

theorem p199_l78 (x y : Fin n → ℝ) :
    sumDistance (correction A c x) (correction A c y) ≤ columnFactor A * sumDistance x y := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => coordinateBound A c x y i)).trans ?_
  rw [Finset.sum_comm,sumDistance,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (le_ciSup (Set.finite_range (fun j => ∑ i, |(1-A) i j|)).bddAbove j) dist_nonneg
abbrev MaximumAbsoluteColumnSumControlsTheTaxicabMetric := @p199_l78

theorem p199_l86 (x y : Fin n → ℝ) :
    squareDistance (correction A c x) (correction A c y) ≤ squareFactor A * squareDistance x y := by
  unfold squareDistance squareFactor
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [Real.dist_eq,sq_abs,differenceFormula]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => (1-A) i j) (fun j => x j-y j)
abbrev FrobeniusSizeControlsTheEuclideanMetric := @p199_l86

theorem p199_l95 [NeZero n] (x y : Fin n → ℝ) :
    dist (correction A c x) (correction A c y) ≤ rowFactor A * dist x y := by
  apply dist_pi_le_iff'.mpr
  intro i
  apply (coordinateBound A c x y i).trans
  calc
    _ ≤ ∑ j, |(1-A) i j| * dist x y := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (le_ciSup (Set.finite_range (fun i => ∑ j, |(1-A) i j|)).bddAbove i) dist_nonneg
abbrev MaximumAbsoluteRowSumControlsTheSupremumMetric := @p199_l95

theorem p199_l104 [NeZero n] (small : columnFactor A < 1 ∨ squareFactor A < 1 ∨ rowFactor A < 1) :
    ∃ d : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, ∃ h : definition_1_6_2 (X := fun _ : Fin n => ℝ) d,
      letI := h.1.toSpace
      letI := h.1.toSpace.toPseudoMetricSpace.toUniformSpace
      CompleteSpace (Fin n → ℝ) ∧ StrongContraction (correction A c) := by
  obtain ⟨taxicab,euclidean,supremum⟩ := example_1_6_3 (fun _ : Fin n => ℝ)
  have complete {d} (conserving : definition_1_6_2 (X := fun _ : Fin n => ℝ) d) :=
    (theorem_10_5_1 conserving).mpr fun _ => inferInstance
  have nonnegative (values : Fin n → ℝ) (positive : ∀ i, 0 ≤ values i) : 0 ≤ ⨆ i, values i :=
    (positive 0).trans (le_ciSup (Set.finite_range _).bddAbove _)
  rcases small with first|second|third
  · exact ⟨_,taxicab,complete taxicab,columnFactor A,
      ⟨nonnegative (fun j => ∑ i, |(1-A) i j|) (fun _ => by positivity),first⟩,p199_l78 A c⟩
  · exact ⟨_,euclidean,complete euclidean,squareFactor A,⟨Real.sqrt_nonneg _,second⟩,p199_l86 A c⟩
  exact ⟨_,supremum,complete supremum,rowFactor A,
    ⟨nonnegative (fun i => ∑ j, |(1-A) i j|) (fun _ => by positivity),third⟩,p199_l95 A c⟩
abbrev OneSmallFactorSuppliesACompleteConservingContractionMetric := @p199_l104

theorem p199_l105 : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, columnFactor A < 1 ∧
    1 ≤ squareFactor A ∧ 1 ≤ rowFactor A := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![3/4,3/4;0,0]
  refine ⟨1-W,?_⟩
  unfold columnFactor rowFactor squareFactor
  simp only [sub_sub_cancel]
  have column : (fun j => ∑ i, |W i j|) = fun _ : Fin 2 => (3:ℝ)/4 := by
    funext j; fin_cases j <;> norm_num [Fin.sum_univ_two,W]
  refine ⟨by rw [column,ciSup_const]; norm_num,Real.le_sqrt_of_sq_le ?_,?_⟩
  · norm_num [Fin.sum_univ_two,W]
  exact le_trans (show 1 ≤ ∑ j, |W 0 j| by norm_num [Fin.sum_univ_two,W])
    (le_ciSup (Set.finite_range (fun i : Fin 2 => ∑ j, |W i j|)).bddAbove 0)
abbrev AColumnTestCanSucceedWhileBothOtherTestsFail := p199_l105

end OSearcoid.MetricSpaces.Chapter10
