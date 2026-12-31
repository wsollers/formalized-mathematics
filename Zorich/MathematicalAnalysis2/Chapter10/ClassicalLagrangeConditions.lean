import Zorich.MathematicalAnalysis2.Chapter10.RegularLevelMultipliers
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitPartialMatrices

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set

local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)
variable {n m : ℕ}

-- Full row rank means the differential maps onto the constraint
-- space. Choose a linear section, continuous by §10.2 Problem 1(a).
theorem sectionOfFullRank (A : E n →L[ℝ] E m) (rank : Function.Surjective A) :
    ∃ R : E m →L[ℝ] E n, Function.RightInverse R A := by
  obtain ⟨R, inverse⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr rank)
  have linear : definition_10_2_1 ℝ R := ⟨map_add R, map_smul R⟩
  exact ⟨⟨R, exercise_10_2_1_a linear⟩, fun z => DFunLike.congr_fun inverse z⟩

-- A scalar multiplier for each equation is the value of the
-- functional in part (c) on the corresponding coordinate vector.
theorem multiplierCoordinates (L : E m →L[ℝ] ℝ) (z : E m) :
    L z = ∑ i, L (EuclideanSpace.basisFun (Fin m) ℝ i) * z i := by
  let basis := EuclideanSpace.basisFun (Fin m) ℝ
  have expansion : ∑ i, z i • basis i = z := basis.sum_repr z
  calc
    _ = L (∑ i, z i • basis i) := congrArg L expansion.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

-- PDF 123:16–17. Use the regular defining equations gᵢ = y₀ᵢ
-- of the surface. First obtain the identity of linear forms.
-- Evaluate on each coordinate axis for the classical equations.
theorem exercise_10_7_6_d {f : E n → ℝ} {g : E n → E m} {x₀ : E n} {y₀ : E m}
    (objective : ContDiff ℝ 1 f) (constraint : ContDiff ℝ 1 g)
    (point : g x₀ = y₀) (rank : Function.Surjective (fderiv ℝ g x₀))
    (extremum : IsLocalExtrOn f {x | g x = y₀} x₀) :
    ∃ c : Fin m → ℝ,
      (∀ h, fderiv ℝ f x₀ h = ∑ i, c i * fderiv ℝ g x₀ h i) ∧
      (∀ j, deriv (fun t : ℝ => f (x₀ + t • EuclideanSpace.basisFun (Fin n) ℝ j)) 0 =
        ∑ i, c i * deriv (fun t : ℝ => g (x₀ + t • EuclideanSpace.basisFun (Fin n) ℝ j) i) 0) ∧
      HasFDerivAt (fun x => f x - ∑ i, c i * (g x i - y₀ i)) (0 : E n →L[ℝ] ℝ) x₀ := by
  obtain ⟨R, sectionIdentity⟩ := sectionOfFullRank _ rank
  obtain ⟨L, factor⟩ := exercise_10_7_6_c_corrected objective constraint point extremum
    R sectionIdentity
  let c := fun i => L (EuclideanSpace.basisFun (Fin m) ℝ i)
  have forms (h : E n) : fderiv ℝ f x₀ h = ∑ i, c i * fderiv ℝ g x₀ h i := by
    rw [factor]
    exact multiplierCoordinates L _
  have df := (objective.differentiable (by simp) x₀).hasFDerivAt
  have dg := (constraint.differentiable (by simp) x₀).hasFDerivAt
  refine ⟨c, forms, ?_, ?_⟩
  · intro j
    let axis := EuclideanSpace.basisFun (Fin n) ℝ j
    have velocity : HasDerivAt (fun t : ℝ => x₀ + t • axis) axis 0 := by
      simpa only [zero_add, one_smul, Pi.add_def] using
        (hasDerivAt_const (x := (0 : ℝ)) x₀).add ((hasDerivAt_id' 0).smul_const axis)
    have objectivePartial := df.comp_hasDerivAt_of_eq 0 velocity (by simp)
    refine objectivePartial.deriv.trans ((forms axis).trans ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [(scalarPartialFromDifferential dg i j).deriv, euclideanOperatorMatrix_entry]
  · have lagrangian : (fun x => f x - ∑ i, c i * (g x i - y₀ i)) =
        fun x => f x - L (g x - y₀) := by
      funext x
      rw [multiplierCoordinates L (g x - y₀)]
      rfl
    have tangent := df.sub (L.hasFDerivAt.comp x₀ (dg.sub_const y₀))
    rw [factor, sub_self] at tangent
    rw [lagrangian]
    exact tangent

abbrev ClassicalLagrangeNecessaryConditions := @exercise_10_7_6_d

end Zorich.MathematicalAnalysis2.Chapter10
