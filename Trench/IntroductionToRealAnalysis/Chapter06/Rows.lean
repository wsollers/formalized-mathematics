import Trench.IntroductionToRealAnalysis.Chapter06.Columns
import Trench.IntroductionToRealAnalysis.Chapter05.Tables
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Real Filter WithLp
open scoped Topology RealInnerProductSpace
open Chapter05 (E ray rowAt)
open Lebl.BasicAnalysis2.Chapter08 (axis part p040_l11)
variable {n : ℕ}

def p377_l108 (f : E n → ℝ) (x : E n) : Mat 1 n := Matrix.of fun _ => part f x

theorem p377_l92 {f : E n → ℝ} {x : E n} (h : DifferentiableAt ℝ f x) :
    (∀ v, fderiv ℝ f x v = act (p377_l108 f x) v 0) ∧
    Tendsto (fun y => (f y-f x-act (p377_l108 f x) (y-x) 0)/‖y-x‖) (𝓝[≠] x) (𝓝 0) := by
  have e (v) : fderiv ℝ f x v = act (p377_l108 f x) v 0 := by
    simpa [theorem_6_1_7_a,p377_l108,smul_eq_mul,mul_comm] using p040_l11 h.hasFDerivAt v
  refine ⟨e,?_⟩
  simp_rw [← e]
  exact (Chapter05.errorTest.mp h.hasFDerivAt).mono_left nhdsWithin_le_nhds

theorem example_6_1_7 :
    let f := fun x : E 3 => 4*x 0^2*x 1*x 2^3
    (∀ x, rowAt f x ![8*x 0*x 1*x 2^3,4*x 0^2*x 2^3,12*x 0^2*x 1*x 2^2]) ∧
    rowAt f !₂[1,-1,2] ![-64,32,-48] := by
  intro f
  have r (x : E 3) : rowAt f x ![8*x 0*x 1*x 2^3,4*x 0^2*x 2^3,12*x 0^2*x 1*x 2^2] := by
    intro i; have d := ray x (axis i)
    change HasDerivAt (fun t : ℝ => f (x+t • axis i)) _ 0
    convert! ((((d 0).pow 2).const_mul 4).mul (d 1)).mul ((d 2).pow 3) using 1
    fin_cases i <;> norm_num [axis,PiLp.single_apply,Matrix.cons_val_two,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring_nf <;> simp
  exact ⟨r,by have h := r !₂[1,-1,2]; norm_num [Matrix.cons_val_two] at h; exact h⟩

theorem exercise_6_1_15_a :
    let f := fun x : E 3 => 3*x 0^2*x 1*x 2
    (∀ x, rowAt f x ![6*x 0*x 1*x 2,3*x 0^2*x 2,3*x 0^2*x 1]) ∧
    rowAt f !₂[1,-1,1] ![-6,3,-3] := by
  intro f
  have r (x : E 3) : rowAt f x ![6*x 0*x 1*x 2,3*x 0^2*x 2,3*x 0^2*x 1] := by
    intro i; have d := ray x (axis i)
    change HasDerivAt (fun t : ℝ => f (x+t • axis i)) _ 0
    convert! ((((d 0).pow 2).const_mul 3).mul (d 1)).mul (d 2) using 1
    fin_cases i <;> norm_num [axis,PiLp.single_apply,Matrix.cons_val_two,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring_nf <;> simp
  exact ⟨r,by have h := r !₂[1,-1,1]; norm_num [Matrix.cons_val_two] at h; exact h⟩

theorem answer_6_1_15_a_counterexample :
    part (fun x : E 3 => 3*x 0^2*x 1*x 2) !₂[2,0,1] 1 ≠ 3*2*1^2 := by
  unfold part
  rw [(exercise_6_1_15_a.1 !₂[2,0,1] 1).lineDeriv]; norm_num [Matrix.cons_val_two]

theorem exercise_6_1_15_b :
    let f := fun x : E 2 => sin (x 0+x 1)
    (∀ x, rowAt f x (fun _ => cos (x 0+x 1))) ∧ rowAt f !₂[π/4,π/4] 0 := by
  intro f
  have r (x : E 2) : rowAt f x (fun _ => cos (x 0+x 1)) := by
    intro i; have d := ray x (axis i)
    change HasDerivAt (fun t : ℝ => f (x+t • axis i)) _ 0
    convert! ((d 0).add (d 1)).sin using 1
    fin_cases i <;> simp [axis,PiLp.single_apply,Matrix.cons_val_two,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.pow_def]
  exact ⟨r,by simpa [show π/4+π/4 = π/2 by ring] using! r !₂[π/4,π/4]⟩

theorem exercise_6_1_15_c :
    let f := fun x : E 3 => x 0*x 1*exp (-x 0*x 2)
    let g := fun x : E 3 => exp (-x 0*x 2) • ![(1-x 0*x 2)*x 1,x 0,-x 0^2*x 1]
    (∀ x, rowAt f x (g x)) ∧ rowAt f !₂[1,2,0] ![2,1,-2] := by
  intro f g
  have r (x : E 3) : rowAt f x (g x) := by
    intro i; have d := ray x (axis i)
    change HasDerivAt (fun t : ℝ => f (x+t • axis i)) _ 0
    convert! ((d 0).mul (d 1)).mul (((d 0).neg.mul (d 2)).exp) using 1
    fin_cases i <;> norm_num [g,axis,PiLp.single_apply,Matrix.cons_val_two,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring_nf <;> simp
  exact ⟨r,by simpa [g] using r !₂[1,2,0]⟩

theorem exercise_6_1_15_d :
    let s := fun x : E 3 => x 0+2*x 1+x 2
    (∀ x, cos (s x) ≠ 0 → rowAt (tan ∘ s) x ((1/cos (s x)^2) • ![1,2,1])) ∧
    rowAt (tan ∘ s) !₂[π/4,-π/8,π/4] ![2,4,2] := by
  intro s
  have r (x : E 3) (h : cos (s x) ≠ 0) : rowAt (tan ∘ s) x ((1/cos (s x)^2) • ![1,2,1]) := by
    intro i; have d := ray x (axis i)
    have u := ((d 0).add ((d 1).const_mul 2)).add (d 2)
    change HasDerivAt (fun t : ℝ => tan (s (x+t • axis i))) _ 0
    convert! (Real.hasDerivAt_tan (by simpa [s] using h)).comp 0 u using 1
    fin_cases i <;> simp [s,axis,PiLp.single_apply,Matrix.cons_val_two,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.pow_def] <;> ring_nf <;> simp
  let a : E 3 := !₂[π/4,-π/8,π/4]
  have e : s a = π/4 := by simp [s,a,Matrix.cons_val_two]; ring
  refine ⟨r,fun i => ?_⟩
  have t := r a (by rw [e,Real.cos_pi_div_four]; positivity) i
  fin_cases i <;> norm_num [e,Real.cos_pi_div_four,div_pow,Real.sq_sqrt,Matrix.cons_val_two] at t <;> exact t

theorem exercise_6_1_15_e [NeZero n] :
    let a : E n := toLp 2 fun _ => 1/√(n:ℝ)
    (∀ x : E n, x ≠ 0 → rowAt norm x (fun i => x i/‖x‖)) ∧
    ‖a‖ = 1 ∧ rowAt norm a (fun _ => 1/√(n:ℝ)) ∧
    ¬DifferentiableAt ℝ (fun x : E n => ‖x‖) 0 := by
  intro a
  have r (x : E n) (h : x ≠ 0) : rowAt norm x (fun i => x i/‖x‖) := by
    intro i
    have d : HasDerivAt (fun t : ℝ => x+t • axis i) (axis i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
    have u := d.norm_sq.sqrt (by simp [h])
    change HasDerivAt (fun t : ℝ => ‖x+t • axis i‖) _ 0
    simp [Real.sqrt_sq,axis,PiLp.inner_apply,PiLp.single_apply] at u
    convert! u using 1; ring
  have t : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : ‖a‖ = 1 := Chapter05.lengthOfSquare zero_le_one (by
    simp [a,div_pow,Real.sq_sqrt,t])
  exact ⟨r,e,by simpa only [e,div_one] using! r a (by intro h; simp [h] at e),
    not_differentiableAt_norm_zero (E n)⟩

abbrev DifferentialAsSingleRow := @p377_l108 -- 377:108-123
abbrev RowActionAndScalarRemainder := @p377_l92 -- 377:92-378:38
abbrev MonomialDifferentialRow := @example_6_1_7 -- 378:39-60
abbrev QuarticDifferentialRow := @exercise_6_1_15_a -- 387:60-62
abbrev SwappedPowersAtUnequalCoordinates := @answer_6_1_15_a_counterexample -- 570:96-107
abbrev SineOfSumRow := @exercise_6_1_15_b -- 387:63-65
abbrev ExponentialProductRow := @exercise_6_1_15_c -- 387:66-68
abbrev TangentOfWeightedSumRow := @exercise_6_1_15_d -- 387:69-71
abbrev NormRowAndEqualCoordinatePoint := @exercise_6_1_15_e -- 387:72-74

end Trench.IntroductionToRealAnalysis.Chapter06
