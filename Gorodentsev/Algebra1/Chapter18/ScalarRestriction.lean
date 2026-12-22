import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open scoped InnerProductSpace
namespace Gorodentsev.Algebra1.Chapter18

theorem p473_l22 (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    Module.finrank ℝ W = 2 * Module.finrank ℂ W := finrank_real_of_complex W
abbrev RealDimension := @p473_l22

theorem p474_l21 {W : Type*} [AddCommGroup W] [Module ℂ W] (F : W →ₗ[ℂ] W) (w : W) :
    F (Complex.I • w) = Complex.I • F w := map_smul F _ _
abbrev ComplexMapsCommuteWithI := @p474_l21

theorem p477_l06 (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Function.Involutive (fun z : V × V => (z.1, -z.2)) := by
  rintro ⟨x, y⟩
  simp
abbrev CoordinateConjugation := @p477_l06

theorem p477_l29 {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : V →ₗ[ℝ] W) (x y : V) : (F x, F (-y)) = (F x, -F y) := by rw [map_neg]
abbrev ConjugationCommutes := @p477_l29

theorem p481_l33 {W : Type*} [AddCommGroup W] [Module ℂ W] (w : W) :
    Complex.I • (Complex.I • w) = -w := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
abbrev ImaginarySquare := @p481_l33

theorem p483_l33 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (u w : W) (z : ℂ) :
    ⟪w, z • u⟫_ℂ = z * ⟪w, u⟫_ℂ ∧ ⟪z • w, u⟫_ℂ = star z * ⟪w, u⟫_ℂ :=
  ⟨inner_smul_right _ _ _, inner_smul_left _ _ _⟩
abbrev HermitianScalarRules := @p483_l33

end Gorodentsev.Algebra1.Chapter18
