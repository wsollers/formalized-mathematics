import OSearcoid.MetricSpaces.Chapter10.FixedPoints
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter09 Set MeasureTheory Real

variable {r : ℝ} (radius : r ∈ Ioo (0 : ℝ) 1) (initial : ℝ)

def heldCurve (f : C(Icc (0 : ℝ) r,ℝ)) (t : ℝ) := f (projIcc 0 r radius.1.le t)

theorem heldIntegrable (f : C(Icc (0 : ℝ) r,ℝ)) (a b : ℝ) :
    IntervalIntegrable (heldCurve radius f) volume a b :=
  (f.continuous.comp (continuous_projIcc (h := radius.1.le))).intervalIntegrable _ _

def exercise_10_12_operator (f : C(Icc (0 : ℝ) r,ℝ)) : C(Icc (0 : ℝ) r,ℝ) where
  toFun x := initial + ∫ t in (0:ℝ)..x.val, heldCurve radius f t
  continuous_toFun := continuous_const.add
    ((intervalIntegral.continuous_primitive (heldIntegrable radius f) 0).comp continuous_subtype_val)
abbrev InitialValuePlusTheRunningIntegral := @exercise_10_12_operator

theorem exercise_10_12_contracts : StrongContraction (exercise_10_12_operator radius initial) := by
  refine ⟨r,⟨radius.1.le,radius.2⟩,fun f g => (ContinuousMap.dist_le
    (mul_nonneg radius.1.le dist_nonneg)).mpr fun x => ?_⟩
  change dist (initial + ∫ t in (0:ℝ)..x.val, heldCurve radius f t)
    (initial + ∫ t in (0:ℝ)..x.val, heldCurve radius g t) ≤ _
  rw [dist_add_left,dist_eq_norm,← intervalIntegral.integral_sub
    (heldIntegrable radius f _ _) (heldIntegrable radius g _ _)]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x.val) (C := dist f g)
    (f := fun t => heldCurve radius f t - heldCurve radius g t) (fun t _ => by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 0 r radius.1.le t))
  rw [sub_zero,abs_of_nonneg x.property.1,mul_comm] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right x.property.2 dist_nonneg)
abbrev RunningIntegralContractsByTheLengthOfTheSegment := @exercise_10_12_contracts

def exponentialCurve (r initial : ℝ) : C(Icc (0 : ℝ) r,ℝ) :=
  ⟨fun x => initial * exp x.val,continuous_const.mul (continuous_exp.comp continuous_subtype_val)⟩

theorem exercise_10_12_fixed (f : C(Icc (0 : ℝ) r,ℝ)) :
    exercise_10_12_operator radius initial f = f ↔ f = exponentialCurve r initial := by
  have fixed : exercise_10_12_operator radius initial (exponentialCurve r initial) =
      exponentialCurve r initial := by
    ext x
    change initial + (∫ t in (0:ℝ)..x.val, heldCurve radius (exponentialCurve r initial) t) =
      initial * exp x.val
    have replace : EqOn (heldCurve radius (exponentialCurve r initial)) (fun t => initial * exp t)
        (uIcc 0 x.val) := by
      rw [uIcc_of_le x.property.1]
      intro t inside
      rw [heldCurve,projIcc_of_mem radius.1.le ⟨inside.1,inside.2.trans x.property.2⟩]
      rfl
    rw [intervalIntegral.integral_congr replace,intervalIntegral.integral_const_mul,
      integral_exp,exp_zero]
    ring
  obtain ⟨z,_,unique,_⟩ := theorem_10_10_3 (exercise_10_12_contracts radius initial)
  exact ⟨fun same => (unique f same).trans (unique _ fixed).symm,fun same => same.symm ▸ fixed⟩
abbrev UniqueIntegralEquationSolutionIsTheScaledExponential := @exercise_10_12_fixed

end OSearcoid.MetricSpaces.Chapter10
