import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Directions
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory Real
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ))
local notation "M" => helper_minor
local notation "V" => helper_value
local notation "d" => definition_10_18
variable {k n : ℕ} {I : Fin (k+1) → Fin n} {x : R n}

def exercise_10_23_square (I : Fin (k+1) → Fin n) (x : R n) := ∑ j, (x (I j))^2
noncomputable abbrev PartialSquaredRadius := @exercise_10_23_square

def exercise_10_23_domain (I : Fin (k+1) → Fin n) := {x | 0 < exercise_10_23_square I x}
noncomputable abbrev RadialFormDomain := @exercise_10_23_domain
local notation "P" => exercise_10_23_square
local notation "E" => exercise_10_23_domain

def helper_radial_contraction (I : Fin (k+1) → Fin n) (f : (R n) → ℝ)
    (J : Fin k → Fin n) (x : R n) :=
  ∑ i : Fin (k+1), if J = I ∘ i.succAbove then (-1:ℝ)^i.val * x (I i) * f x else 0
noncomputable abbrev WeightedRadialContraction := @helper_radial_contraction
local notation "C" => helper_radial_contraction

def helper_radial_weight (I : Fin (k+1) → Fin n) (x : R n) := (√(P I x)^(k+1))⁻¹
noncomputable abbrev InverseRadialPower := @helper_radial_weight
local notation "w" => helper_radial_weight

def exercise_10_23 (I : Fin (k+1) → Fin n) := C I (w I)
noncomputable abbrev RadialAngularForms := @exercise_10_23

theorem helper_contraction_value (I : Fin (k+1) → Fin n) (f : (R n) → ℝ) (x : R n)
    (W : Fin k → R n) :
    V (C I f) x W = f x * M I (Fin.cons x W) := by
  rw [helper_minor_column,Finset.mul_sum]
  simp only [helper_value,helper_radial_contraction,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring
noncomputable abbrev RadialContractionEvaluation := @helper_contraction_value

theorem helper_contraction_regular {f : (R n) → ℝ} {U : Set (R n)}
    (c : ContDiffOn ℝ 1 f U) (I : Fin (k+1) → Fin n) (J) : ContDiffOn ℝ 1 (C I f J) U := by
  apply ContDiffOn.sum
  intro i _
  by_cases e : J = I ∘ i.succAbove
  · simp only [if_pos e]; exact ContDiffOn.mul (by fun_prop) c
  simp only [if_neg e]; exact contDiffOn_const
noncomputable abbrev SmoothRadialContraction := @helper_contraction_regular

theorem helper_contraction_diff {f : (R n) → ℝ} (h : DifferentiableAt ℝ f x)
    (I : Fin (k+1) → Fin n) (W : Fin k → R n) (y : R n) :
    (∑ J, fderiv ℝ (C I f J) x y * M J W) =
      fderiv ℝ f x y * M I (Fin.cons x W) + f x * M I (Fin.cons y W) := by
  have e (J : Fin k → Fin n) :
      fderiv ℝ (C I f J) x y = C I (fun _ => fderiv ℝ f x y) J x + C I (fun _ => f x) J y := by
    have b (i : Fin (k+1)) : DifferentiableAt ℝ (fun z : R n =>
        if J = I ∘ i.succAbove then (-1:ℝ)^i.val * z (I i) * f z else 0) x := by
      by_cases a : J = I ∘ i.succAbove <;> simp only [a,if_true,if_false] <;> fun_prop
    unfold helper_radial_contraction
    rw [fderiv_fun_sum (fun i _ => b i),ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : J = I ∘ i.succAbove
    · simp only [if_pos a]
      have l := ((hasFDerivAt_apply (𝕜 := ℝ) (I i) x).const_mul ((-1:ℝ)^i.val)).mul h.hasFDerivAt
      change HasFDerivAt (fun z => (-1:ℝ)^i.val * z (I i) * f z) _ x at l
      rw [l.fderiv]
      simp; ring
    simp [a]
  simp_rw [e,add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (helper_contraction_value I (fun _ => fderiv ℝ f x y) x W)
    (helper_contraction_value I (fun _ => f x) y W)
noncomputable abbrev DifferentiateRadialContraction := @helper_contraction_diff

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
