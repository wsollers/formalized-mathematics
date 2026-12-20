import Trench.IntroductionToRealAnalysis.Chapter05.Differential
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology RealInnerProductSpace
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n : ℕ}

theorem ray (x v : E n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))

def cubic3 (x : E 3) := 3*x 0*x 1*x 2+2*x 0^2+x 2^2

theorem example_5_3_1 (x : E 3) : rates cubic3 x (fun v =>
    (3*x 1*x 2+4*x 0)*v 0+3*x 0*x 2*v 1+(3*x 0*x 1+2*x 2)*v 2) := by
  intro v
  unfold HasLineDerivAt cubic3
  have d := ray x v
  convert! ((((d 0).const_mul 3).mul (d 1) |>.mul (d 2)).add
    (((d 0).pow 2).const_mul 2)).add ((d 2).pow 2) using 1 <;> (try funext t) <;> norm_num <;> ring

theorem example_5_3_2 (x : E 3) (i : Fin 3) : HasPartial cubic3
    (![3*x 1*x 2+4*x 0,3*x 0*x 2,3*x 0*x 1+2*x 2] i) x i := by
  have u := example_5_3_1 x (axis i)
  fin_cases i <;> simpa [axis,EuclideanSpace.single_apply] using u

theorem exercise_5_3_1_a (x : E 2) : definition_5_3_1
    (fun z : E 2 => z 0^2+2*z 0*z 1*cos (z 0)) x !₂[1/√3,-√(2/3)]
    (2/√3*(x 0+x 1*cos (x 0)-x 0*x 1*sin (x 0))-2*√(2/3)*x 0*cos (x 0)) := by
  refine ⟨lengthOfSquare zero_le_one ?_,?_⟩
  · norm_num [Fin.sum_univ_succ,div_pow,Real.sq_sqrt]
  have d := ray x !₂[1/√3,-√(2/3)]
  unfold HasLineDerivAt
  convert! ((d 0).pow 2).add ((((d 0).const_mul 2).mul (d 1)).mul (d 0).cos) using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,Pi.mul_def,Pi.add_def,Pi.pow_def] <;> ring

theorem exercise_5_3_1_b (x : E 3) : definition_5_3_1
    (fun z : E 3 => exp (-z 0+z 1^2+2*z 2)) x !₂[1/√3,-1/√3,1/√3]
    ((1-2*x 1)/√3*exp (-x 0+x 1^2+2*x 2)) := by
  refine ⟨lengthOfSquare zero_le_one ?_,?_⟩
  · norm_num [Fin.sum_univ_succ,div_pow,Real.sq_sqrt]
  have d := ray x !₂[1/√3,-1/√3,1/√3]
  unfold HasLineDerivAt
  convert! (((d 0).neg.add ((d 1).pow 2)).add ((d 2).const_mul 2)).exp using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,Pi.mul_def,Pi.add_def,Pi.pow_def] <;> ring

theorem radialD (x v : E n) :
    HasDerivAt (fun t : ℝ => ‖x+t • v‖^2) (2*∑ i, x i*v i) 0 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (ray x v i).pow 2) using 1
  all_goals (try funext t) <;> simp [Finset.mul_sum,mul_assoc]

def ones (n : ℕ) : E n := WithLp.toLp 2 (fun _ => 1)

theorem exercise_5_3_1_c [NeZero n] (x : E n) :
    definition_5_3_1 (fun z => ‖z‖^2) x ((√(n:ℝ))⁻¹ • ones n) (2/√(n:ℝ)*∑ i, x i) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sqrt_nonneg _),
      show ‖ones n‖ = √(n:ℝ) from lengthOfSquare (sqrt_nonneg _) (by simp [ones,sq_sqrt])]
    exact inv_mul_cancel₀ (by exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).ne')
  · unfold HasLineDerivAt
    convert! radialD x ((√(n:ℝ))⁻¹ • ones n) using 1
    simp [ones,← Finset.sum_mul]; ring

def log3 (x : E 3) := log (1+x 0+x 1+x 2)

theorem log3D (x v : E 3) (p : 0 < 1+x 0+x 1+x 2) :
    HasLineDerivAt ℝ log3 ((v 0+v 1+v 2)/(1+x 0+x 1+x 2)) x v := by
  have d := ray x v
  simpa [HasLineDerivAt,log3] using ((((d 0).const_add 1).add (d 1)).add (d 2)).log
    (by simpa using p.ne')

theorem exercise_5_3_1_d (x : E 3) (p : 0 < 1+x 0+x 1+x 2) :
    definition_5_3_1 log3 x !₂[0,1,0] (1/(1+x 0+x 1+x 2)) := by
  exact ⟨lengthOfSquare zero_le_one (by norm_num [Fin.sum_univ_succ]),
    by simpa using log3D x !₂[0,1,0] p⟩

def tilted (x : E 2) := x 0*x 1*sin (x 0)/(x 0^2+x 1^2)

theorem exercise_5_3_2 (v : E 2) (p : ‖v‖ = 1) :
    HasLineDerivAt ℝ tilted (v 0^2*v 1) 0 v := by
  have e : v 0^2+v 1^2 = 1 := by rw [← sq2,p]; norm_num
  have h : (fun t : ℝ => tilted (0+t • v)) = fun t => v 0*v 1*sin (t*v 0) := by
    funext t; by_cases k : t = 0
    · simp [k,tilted]
    · simp [tilted,mul_pow,← mul_add,e]; field_simp
  rw [HasLineDerivAt,h]
  convert! ((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).sin.const_mul (v 0*v 1) using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,Pi.mul_def,Pi.add_def,Pi.pow_def] <;> ring

def bearing (x y : E n) := ‖y-x‖⁻¹ • (y-x)

theorem p345_l67_counterexample :
    let x₀ : E 3 := !₂[1,1,-2]
    let x₁ : E 3 := !₂[3,2,-1]
    x₀ ≠ x₁ ∧ ∃ x : E 3, ¬‖bearing x x₁‖ = 1 := by
  intro x₀ x₁
  refine ⟨fun h => ?_,x₁,by simp [bearing]⟩
  have := congrArg (fun z : E 3 => z 0) h
  norm_num [x₀,x₁] at this

theorem p345_l68 {x y : E n} (p : y ≠ x) :
    ‖bearing x y‖ = 1 ∧ ‖y-x‖ • bearing x y = y-x := by
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr p)
  rw [bearing,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ h,smul_inv_smul₀ h]
  exact ⟨rfl,rfl⟩

theorem exercise_5_3_3_a :
    HasLineDerivAt ℝ (fun z : E 3 => sin (π*z 0*z 1*z 2)) (-5*π/√6)
      !₂[1,1,-2] (bearing !₂[1,1,-2] !₂[3,2,-1]) := by
  have e : ‖(!₂[3,2,-1] : E 3)-!₂[1,1,-2]‖ = √6 :=
    lengthOfSquare (sqrt_nonneg _) (by norm_num [Fin.sum_univ_succ])
  have d := ray !₂[1,1,-2] (bearing !₂[1,1,-2] !₂[3,2,-1])
  unfold HasLineDerivAt
  convert! ((((d 0).const_mul π).mul (d 1)).mul (d 2)).sin using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,bearing,e,show π*(-2) = -(2*π) by ring,cos_two_pi] <;> ring

theorem exercise_5_3_3_b :
    HasLineDerivAt ℝ (fun z : E 3 => exp (-(z 0^2+z 1^2+2*z 2))) (-2*exp 1)
      !₂[1,0,-1] (bearing !₂[1,0,-1] !₂[2,0,-1]) := by
  have e : ‖(!₂[2,0,-1] : E 3)-!₂[1,0,-1]‖ = 1 :=
    lengthOfSquare (by norm_num) (by norm_num [Fin.sum_univ_succ])
  have d := ray !₂[1,0,-1] (bearing !₂[1,0,-1] !₂[2,0,-1])
  unfold HasLineDerivAt
  convert! ((((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).const_mul 2)).neg.exp using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,bearing,e] <;> ring

theorem exercise_5_3_3_c : HasLineDerivAt ℝ log3 0 !₂[1,0,1]
    (bearing !₂[1,0,1] !₂[3,0,-1]) := by
  convert! log3D !₂[1,0,1] (bearing !₂[1,0,1] !₂[3,0,-1]) (by norm_num [Matrix.cons_val_two]) using 1 <;>
    (try funext t) <;> norm_num [Matrix.cons_val_two,bearing] <;> ring

theorem exercise_5_3_3_d [NeZero n] : HasLineDerivAt ℝ (fun z : E n => ‖z‖^4) 0 0
    (bearing 0 (ones n)) := by
  unfold HasLineDerivAt
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  simpa only [Pi.pow_def,zero_add,PiLp.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero] using!
    (radialD 0 (bearing 0 (ones n))).pow 2

theorem exercise_5_3_4 {f : E 2 → ℝ} {x v : E 2} {a : ℝ} (h : ‖v‖ = 1) :
    (∀ t : ℝ, dist (x+t • v) x = |t|) ∧
    (definition_5_3_1 f x v a ↔
      Tendsto (fun t : ℝ => (f (x+t • v)-f x)/t) (𝓝[≠] 0) (𝓝 a)) ∧
    (definition_5_3_1 f x v a →
      HasDerivAt (fun t : ℝ => (x+t • v,f (x+t • v))) (v,a) 0) := by
  refine ⟨fun t => by simp [dist_eq_norm,norm_smul,h],by simp [p327_l15,h],fun d => ?_⟩
  have u : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact u.prodMk (show HasDerivAt (fun t : ℝ => f (x+t • v)) a 0 from d.2)

theorem exercise_5_3_19_b {f : E n → ℝ} {x : E n} (h : DifferentiableAt ℝ f x) :
    let w : E n := WithLp.toLp 2 (part f x)
    (∀ v : E n, ‖v‖ = 1 → lineDeriv ℝ f x v ≤ ‖w‖) ∧
    (w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 ∧ lineDeriv ℝ f x (‖w‖⁻¹ • w) = ‖w‖) ∧
    (w = 0 → ∀ v, lineDeriv ℝ f x v = 0) := by
  intro w
  have k (v) : lineDeriv ℝ f x v = ⟪v,w⟫ := by
    rw [(exercise_5_3_19_a h v).lineDeriv]; simp [PiLp.inner_apply,w,mul_comm]
  refine ⟨fun v hv => by rw [k]; simpa [hv] using real_inner_le_norm v w,fun e => ?_,
    fun e v => by rw [k,e,inner_zero_right]⟩
  have p := norm_pos_iff.mpr e
  constructor
  · simp [norm_smul,abs_of_pos p,inv_mul_cancel₀ p.ne']
  · rw [k,real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp

theorem answer_5_3_19_b {f : E n → ℝ} {x v : E n} (h : DifferentiableAt ℝ f x)
    (hv : ‖v‖ = 1) :
    let w : E n := WithLp.toLp 2 (part f x)
    lineDeriv ℝ f x v = ‖w‖ ↔ w = 0 ∨ v = ‖w‖⁻¹ • w := by
  intro w
  have d := exercise_5_3_19_b h
  by_cases e : w = 0
  · exact iff_of_true (by rw [d.2.2 e v,e,norm_zero]) (Or.inl e)
  have q := d.2.1 e
  rw [or_iff_right e]
  refine ⟨fun a => ?_,fun a => a.symm ▸ q.2⟩
  have k : ⟪v,w⟫ = ‖w‖ := by
    rw [← a,(exercise_5_3_19_a h v).lineDeriv]
    simp [PiLp.inner_apply,w,mul_comm]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,hv,q.1,real_inner_smul_right,k,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  norm_num

abbrev ThreeVariableCubicSlopes := @example_5_3_1 -- 327:18-57
abbrev ThreeVariableCubicPartials := @example_5_3_2 -- 328:36-62
abbrev ObliqueCosineSlope := @exercise_5_3_1_a -- 345:17-27
abbrev ObliqueExponentialSlope := @exercise_5_3_1_b -- 345:28-40
abbrev DiagonalRadialSlope := @exercise_5_3_1_c -- 345:41-49
abbrev LogarithmicAxisSlope := @exercise_5_3_1_d -- 345:50-52
abbrev NonlinearUnitDirectionResponse := @exercise_5_3_2 -- 345:53-66
abbrev NoDirectionFromAnUnspecifiedOrigin := @p345_l67_counterexample -- 345:67-68
abbrev UnitBearingFromTheSpecifiedBase := @p345_l68 -- 345:67-68
abbrev ProductPhaseTowardsSecondPoint := @exercise_5_3_3_a -- 345:69-72
abbrev ExponentialTowardsSecondPoint := @exercise_5_3_3_b -- 345:73-76
abbrev ConstantLogarithmOnBearing := @exercise_5_3_3_c -- 345:77-80
abbrev VanishingQuarticBearing := @exercise_5_3_3_d -- 345:81-84
abbrev SignedSlopeInVerticalSection := @exercise_5_3_4 -- 345:85-87
abbrev MaximumUnitSlopeAndFlatCase := @exercise_5_3_19_b -- 347:59-60
abbrev TheUniqueMaximizerWhenTheGradientIsNonzero := @answer_5_3_19_b -- 569:17-18

end Trench.IntroductionToRealAnalysis.Chapter05
