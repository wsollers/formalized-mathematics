import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Algebras
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real Polynomial

def exercise_7_21_set : Set C(Circle,ℂ) :=
  {f | ∃ p : Polynomial ℂ, ∀ z : Circle, f z = p.eval (z : ℂ)}
noncomputable abbrev CirclePolynomials := @exercise_7_21_set

def helper_param (t : ℝ) : Circle :=
  ⟨circleMap 0 1 t,mem_sphere_zero_iff_norm.mpr (by simp)⟩
noncomputable abbrev CircleParam := @helper_param

def exercise_7_21_integral (f : C(Circle,ℂ)) :=
  ∫ t in (0:ℝ)..2*π, f (CircleParam t) * (CircleParam t : ℂ)
noncomputable abbrev CircleFirstMoment := @exercise_7_21_integral

theorem exercise_7_21_closure {f : C(Circle,ℂ)} (h : f ∈ closure CirclePolynomials) :
    CircleFirstMoment f = 0 := by
  have T : Continuous CircleParam := by
    unfold CircleParam helper_param
    fun_prop
  have A : Continuous CircleFirstMoment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (g : C(Circle,ℂ)) t => g (CircleParam t) * (CircleParam t : ℂ))
    unfold Function.uncurry
    fun_prop
  suffices closure CirclePolynomials ⊆ {g | CircleFirstMoment g = 0} from this h
  apply closure_minimal _ (isClosed_eq A continuous_const)
  rintro g ⟨p,P⟩
  have D : Differentiable ℂ (fun z => p.eval z * z) := p.differentiable.mul differentiable_id
  have J := DiffContOnCl.circleAverage (c := (0:ℂ)) (R := (1:ℝ)) (D.diffContOnCl)
  simp only [Real.circleAverage,mul_zero,smul_eq_zero] at J
  change CircleFirstMoment g = 0
  simp only [CircleFirstMoment,exercise_7_21_integral,P]
  exact J.resolve_left (by positivity)
noncomputable abbrev CircleMomentVanishesOnClosure := @exercise_7_21_closure

theorem exercise_7_21 :
    SeparatesPoints CirclePolynomials ∧ VanishesNowhere CirclePolynomials ∧
    ∃ f : C(Circle,ℂ), f ∉ closure CirclePolynomials := by
  refine ⟨fun x y h => ⟨⟨Subtype.val,continuous_subtype_val⟩,⟨Polynomial.X,by simp⟩,
    fun e => h (Subtype.ext e)⟩,fun x => ⟨1,⟨1,by simp⟩,by simp⟩,?_⟩
  let f : C(Circle,ℂ) := ⟨fun z => (z : ℂ)⁻¹,
    continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)⟩
  refine ⟨f,fun h => ?_⟩
  have A := exercise_7_21_closure h
  have B (z : Circle) : f z * (z:ℂ) = 1 := inv_mul_cancel₀ z.coe_ne_zero
  simp [CircleFirstMoment,exercise_7_21_integral,B,intervalIntegral.integral_const,Real.pi_ne_zero] at A
noncomputable abbrev AnalyticPolynomials := @exercise_7_21
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
