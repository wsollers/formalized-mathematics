import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Pointwise

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real Chapter06

theorem example_7_5 :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => sin (n*x)/√n) (fun _ => 0) atTop ∧
    (∀ (n : ℕ) (x : ℝ), HasDerivAt (fun t : ℝ => sin (n*t)/√n) (√n*cos (n*x)) x) ∧
    Tendsto (fun n : ℕ => √(n:ℝ)*cos (n*0)) atTop atTop ∧
    ∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x := by
  have T : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,?_,by simpa using T,fun x => hasDerivAt_const x _⟩
  · intro ε he
    filter_upwards [(tendsto_const_nhds.div_atTop T (a := (1:ℝ))).eventually
      (gt_mem_nhds he)] with n hn x
    rw [dist_comm,Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (abs_sin_le_one _) (sqrt_nonneg _)).trans_lt hn
  intro n x
  convert! (((hasDerivAt_id' x).const_mul (n:ℝ)).sin.div_const (√n)) using 1
  by_cases e : n = 0
  · simp [e]
  have p : 0 < √(n:ℝ) := by positivity
  simp only [mul_one]
  rw [eq_div_iff p.ne']
  nlinarith [congrArg (fun z => z*cos (n*x)) (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]
noncomputable abbrev OscillatoryDerivatives := @example_7_5

theorem example_7_6_pointwise (k : ℕ) :
    PointwiseLimit (fun (n : ℕ) (x : ℝ) => (n:ℝ)^k*x*(1-x^2)^n) (fun _ => 0) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|p
  · simp [← e]
  have T := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (show 0 ≤ 1-x^2 by nlinarith [hx.2]) (by nlinarith)).mul_const x
  rw [zero_mul] at T
  exact T.congr' (Eventually.of_forall fun _ => by ring)
noncomputable abbrev PolynomialSpikeLimit := @example_7_6_pointwise

theorem example_7_6_area (n : ℕ) (c : ℝ) :
    RiemannIntegral (fun t => c*t*(1-t^2)^n) 0 1 = c/(2*n+2) := by
  let F := fun t : ℝ => -(c/(2*n+2))*(1-t^2)^(n+1)
  have H : RiemannIntegrable (fun t => c*t*(1-t^2)^n) 0 1 :=
    theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (by fun_prop)
  rw [theorem_6_21 H (F := F) (by unfold F; fun_prop) (by
    intro t _
    convert! ((((hasDerivAt_id' t).pow 2).const_sub 1).pow (n+1)).const_mul (-(c/(2*n+2))) using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp; ring)]
  simp [F]
noncomputable abbrev PolynomialSpikeIntegral := @example_7_6_area

theorem example_7_6 :
    Tendsto (fun n : ℕ => RiemannIntegral (fun t => (n:ℝ)^2*t*(1-t^2)^n) 0 1) atTop atTop ∧
    Tendsto (fun n : ℕ => RiemannIntegral (fun t => (n:ℝ)*t*(1-t^2)^n) 0 1) atTop (𝓝 (1/2)) ∧
    RiemannIntegral (fun _ => 0) 0 1 = 0 := by
  have T := (example_7_2.1 1).div_const 2
  simp only [Nat.cast_one] at T
  have U : Tendsto (fun n : ℕ => (n:ℝ)/(2*n+2)) atTop (𝓝 (1/2)) :=
    T.congr' (Eventually.of_forall fun n => by field_simp)
  simp only [example_7_6_area]
  refine ⟨?_,U,(helper_constant zero_le_one (monotone_id.monotoneOn _) 0).2.trans (by simp)⟩
  exact (tendsto_natCast_atTop_atTop.atTop_mul_pos (by norm_num : (0:ℝ)<1/2) U).congr'
    (Eventually.of_forall fun n => by ring)
noncomputable abbrev ConcentratingIntegrals := @example_7_6

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
