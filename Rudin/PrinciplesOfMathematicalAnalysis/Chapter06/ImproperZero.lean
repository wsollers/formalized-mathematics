import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.CantorIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real

def exercise_6_7_improper (f : ℝ → ℝ) (L : ℝ) : Prop :=
  (∀ t ∈ Ioc (0:ℝ) 1, RiemannIntegrable f t 1) ∧
    Tendsto (fun t => RiemannIntegral f t 1) (𝓝[>] 0) (𝓝 L)
noncomputable abbrev HasImproperIntegralAtZero := @exercise_6_7_improper

theorem exercise_6_7 (H : RiemannIntegrable f 0 1) :
    HasImproperIntegralAtZero f (RiemannIntegral f 0 1) := by
  refine ⟨fun t ht => (theorem_6_12_c H ht.1.le ht.2).2.1,?_⟩
  have T := (theorem_6_20 H).continuousOn 0 (left_mem_Icc.mpr zero_le_one)
  have A := T.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 from
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have L := A.const_sub (RiemannIntegral f 0 1)
  rw [show IntegralPrimitive f 0 0 = 0 from (helper_singleton f id 0).2,sub_zero] at L
  apply L.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact sub_eq_of_eq_add' (theorem_6_12_c H ht.1.le ht.2).2.2.symm
noncomputable abbrev ProperImproperAgreement := @exercise_6_7

def exercise_6_7_function (t : ℝ) := sin (1/t)-cos (1/t)/t
noncomputable abbrev ConditionalIntegrandAtZero := @exercise_6_7_function

def helper_log_primitive (t : ℝ) := log t/2-t*sin (2/t)/4-2*t
noncomputable abbrev LogarithmicMinorantPrimitive := @helper_log_primitive

def helper_log_density (t : ℝ) := cos (1/t)^2/t-sin (2/t)/4-2
noncomputable abbrev LogarithmicMinorantDensity := @helper_log_density

theorem helper_log_derivative (ht : 0 < x) :
    HasDerivAt LogarithmicMinorantPrimitive (LogarithmicMinorantDensity x) x := by
  have I := hasDerivAt_id' x
  have D := ((hasDerivAt_const x (2:ℝ)).div I ht.ne').sin
  convert! (((I.log ht.ne').div_const 2).sub ((I.mul D).div_const 4)).sub (I.const_mul 2) using 1
  unfold LogarithmicMinorantDensity helper_log_density
  simp only [Pi.mul_apply,Pi.div_apply]
  rw [show 2/x = 2*(1/x) by ring,Real.cos_two_mul]
  field_simp
  ring
noncomputable abbrev DerivativeOfLogarithmicMinorant := @helper_log_derivative

theorem helper_log_bound (x : ℝ) :
    LogarithmicMinorantDensity x ≤ |ConditionalIntegrandAtZero x| := by
  have A := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (1/x))
    (abs_nonneg (ConditionalIntegrandAtZero x))
  rw [← abs_mul,one_mul] at A
  have T := (neg_le_abs _).trans A
  have B := mul_le_mul (Real.abs_cos_le_one (1/x)) (Real.abs_sin_le_one (1/x))
    (abs_nonneg _) zero_le_one
  rw [← abs_mul] at B
  unfold LogarithmicMinorantDensity helper_log_density
  unfold ConditionalIntegrandAtZero exercise_6_7_function at *
  have J : -(cos (1/x)*(sin (1/x)-cos (1/x)/x)) =
      cos (1/x)^2/x-cos (1/x)*sin (1/x) := by ring
  rw [J] at T
  linarith [(abs_le.mp B).2,Real.neg_one_le_sin (2/x)]
noncomputable abbrev LogarithmicMinorantBound := @helper_log_bound

theorem exercise_6_7_conditional :
    HasImproperIntegralAtZero ConditionalIntegrandAtZero (Real.sin 1) ∧
    Tendsto (fun t => RiemannIntegral (fun x => |ConditionalIntegrandAtZero x|) t 1)
      (𝓝[>] 0) atTop := by
  let F := Chapter05.example_5_6 1
  have C (t : ℝ) (ht : 0 < t) : ContinuousAt ConditionalIntegrandAtZero t := by
    unfold ConditionalIntegrandAtZero exercise_6_7_function
    fun_prop (disch := positivity)
  have H (t : ℝ) (h : t ∈ Ioc (0:ℝ) 1) : RiemannIntegrable ConditionalIntegrandAtZero t 1 :=
    theorem_6_8 h.2 (monotone_id.monotoneOn _) fun y hy => (C y (h.1.trans_le hy.1)).continuousWithinAt
  constructor
  · refine ⟨H,?_⟩
    have T := (Chapter05.example_5_6_cont.continuousAt (x := 0)).tendsto.const_sub (sin 1)
    rw [show Chapter05.example_5_6 1 0 = 0 by simp [Chapter05.example_5_6],sub_zero] at T
    apply (T.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have A := theorem_6_21 (H t ht) Chapter05.example_5_6_cont.continuousOn
      (fun y hy => by
        convert! (Chapter05.example_5_6_away (ht.1.trans hy.1).ne').1 using 1
        unfold ConditionalIntegrandAtZero exercise_6_7_function
        ring)
    simpa [Chapter05.example_5_6] using A.symm
  apply tendsto_atTop.2
  intro b
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (2*(LogarithmicMinorantPrimitive 1-b-1)))]
    with t ht hL
  have J (u : ℝ) (hu : u ∈ Icc t 1) := helper_log_derivative (ht.1.trans_le hu.1)
  have K : RiemannIntegrable LogarithmicMinorantDensity t 1 := by
    apply theorem_6_8 ht.2 (monotone_id.monotoneOn _)
    intro y hy
    have p := ht.1.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    unfold LogarithmicMinorantDensity helper_log_density
    fun_prop (disch := positivity)
  have E := theorem_6_21 K (fun y hy => (J y hy).continuousAt.continuousWithinAt)
    (fun y hy => J y (Ioo_subset_Icc_self hy))
  have B := theorem_6_12_b K (theorem_6_13_abs (H t ht)).1 (fun y _ => helper_log_bound y)
  apply le_trans _ B
  change b ≤ RiemannIntegral _ _ _
  rw [E]
  have U : LogarithmicMinorantPrimitive t ≤ log t/2+1 := by
    unfold LogarithmicMinorantPrimitive helper_log_primitive
    nlinarith [ht.1,ht.2,mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2/t)) ht.1.le]
  linarith
noncomputable abbrev ConditionalButNotAbsoluteAtZero := @exercise_6_7_conditional

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
