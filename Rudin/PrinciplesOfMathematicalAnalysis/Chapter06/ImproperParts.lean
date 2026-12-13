import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralTest
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ImproperZero

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {F G : ℝ → ℝ}

theorem exercise_6_9 {L R : ℝ} {l : Filter ℝ} {u v : ℝ → ℝ}
    (h : ∀ᶠ t in l, RiemannIntegrable f (u t) (v t) ∧ RiemannIntegrable g (u t) (v t) ∧
      ContinuousOn F (Icc (u t) (v t)) ∧ ContinuousOn G (Icc (u t) (v t)) ∧
      (∀ x ∈ Ioo (u t) (v t), HasDerivAt F (f x) x) ∧
      (∀ x ∈ Ioo (u t) (v t), HasDerivAt G (g x) x))
    (B : Tendsto (fun t => F (v t)*G (v t)-F (u t)*G (u t)) l (𝓝 R))
    (A : Tendsto (fun t => RiemannIntegral (fun x => f x*G x) (u t) (v t)) l (𝓝 L)) :
    Tendsto (fun t => RiemannIntegral (fun x => F x*g x) (u t) (v t)) l (𝓝 (R-L)) := by
  apply (B.sub A).congr'
  filter_upwards [h] with t ht
  obtain ⟨H,K,C,D,E,J⟩ := ht
  exact (theorem_6_22 H K C D E J).symm
noncomputable abbrev IntegrationByPartsWithMovingEndpoints := @exercise_6_9

open Real

theorem helper_reciprocal (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => 1/(1+t)) (-(1/(1+x)^2)) x := by
  convert! (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_add 1) (by positivity) using 1
  ring
noncomputable abbrev ReciprocalShiftDerivative := @helper_reciprocal

theorem exercise_6_9_sine :
    AbsoluteConvergenceAtInfinity (fun t => sin t/(1+t)^2) 0 ∧
    ∃ L, HasImproperIntegralAtInfinity (fun t => sin t/(1+t)^2) 0 L := by
  have K (b : ℝ) (hb : 0 ≤ b) : RiemannIntegrable (fun t => 1/(1+t)^2) 0 b := by
    apply theorem_6_8 hb (monotone_id.monotoneOn _)
    intro t ht
    have := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  apply helper_dominated_infinite (M := 1) _ K
  · intro t ht
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+t)^2)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
  · intro b hb
    have E := theorem_6_21 (K b hb) (F := fun t => -(1/(1+t)))
      (fun t ht => (helper_reciprocal ht.1).neg.continuousAt.continuousWithinAt)
      (fun t ht => by simpa using! (helper_reciprocal ht.1.le).neg)
    rw [E]
    norm_num
    exact by linarith [show 0 < (1+b)⁻¹ by positivity]
  intro b hb
  apply theorem_6_8 hb (monotone_id.monotoneOn _)
  intro t ht
  have := ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

noncomputable abbrev AbsoluteConvergenceOfSineIntegral := @exercise_6_9_sine

theorem exercise_6_9_equality :
    ∃ L, HasImproperIntegralAtInfinity (fun t => cos t/(1+t)) 0 L ∧
      HasImproperIntegralAtInfinity (fun t => sin t/(1+t)^2) 0 L := by
  obtain ⟨L,H,T⟩ := exercise_6_9_sine.2
  refine ⟨L,⟨?_,?_⟩,H,T⟩
  · intro b hb
    apply theorem_6_8 hb (monotone_id.monotoneOn _)
    intro t ht
    have := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have P : Tendsto (fun b : ℝ => sin b/(1+b)) atTop (𝓝 0) := by
    have U : Tendsto (fun b : ℝ => 1+b) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    apply squeeze_zero_norm' _ U.inv_tendsto_atTop
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+b),← one_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
  have J := P.add T
  rw [zero_add] at J
  apply J.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  have K := theorem_6_8 hb (monotone_id.monotoneOn _) Real.continuous_cos.continuousOn
  have V : RiemannIntegrable (fun t => -(1/(1+t)^2)) 0 b := by
    apply theorem_6_8 hb (monotone_id.monotoneOn _)
    intro t ht
    have := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have A := theorem_6_22 V K (F := fun t => 1/(1+t)) (G := sin)
    (fun t ht => (helper_reciprocal ht.1).continuousAt.continuousWithinAt)
    Real.continuous_sin.continuousOn (fun t ht => helper_reciprocal ht.1.le)
    (fun t _ => Real.hasDerivAt_sin t)
  have E := (theorem_6_12_scale (H b hb) (-1)).2
  rw [show (fun t : ℝ => 1/(1+t)*cos t) = (fun t => cos t/(1+t)) by funext t; ring,
      show (fun t : ℝ => -(1/(1+t)^2)*sin t) = (fun t => -1*(sin t/(1+t)^2)) by funext t; ring] at A
  unfold RiemannIntegral definition_6_1_value at *
  rw [A,E,sin_zero]
  ring
noncomputable abbrev EqualityOfImproperTrigonometricIntegrals := @exercise_6_9_equality


theorem exercise_6_9_not_absolute :
    ¬AbsoluteConvergenceAtInfinity (fun t => cos t/(1+t)) 0 := by
  let u := fun t : ℝ => log (1+t)/2 + (sin (2*t)/4+1)/(1+t)
  let v := fun t : ℝ => cos t ^ 2/(1+t)-(sin (2*t)/4+1)/(1+t)^2
  have D (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (v t) t := by
    have J := (hasDerivAt_id' t).const_add 1
    have T := ((((hasDerivAt_id' t).const_mul 2).sin.div_const 4).add_const 1)
    convert! (((J.log (by positivity)).div_const 2).add (T.div J (by positivity))) using 1
    unfold v
    simp only [Real.cos_two_mul,Pi.add_apply,Pi.mul_apply,Pi.div_apply]
    field_simp
    ring
  have A (t : ℝ) (ht : 0 ≤ t) : v t ≤ |cos t/(1+t)| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+t)]
    unfold v
    have J : cos t^2 ≤ |cos t| := by
      nlinarith [abs_cos_le_one t,abs_nonneg (cos t),sq_abs (cos t)]
    exact (sub_le_self _ (div_nonneg (by linarith [Real.neg_one_le_sin (2*t)]) (by positivity))).trans
      (div_le_div_of_nonneg_right J (by positivity))
  rintro ⟨L,H,T⟩
  obtain ⟨b,hb,hl,hB⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).eventually
      (eventually_gt_atTop (2*(L+1+u 0)))).and (T.eventually (gt_mem_nhds (lt_add_one L))))).exists
  have K : RiemannIntegrable v 0 b := by
    apply theorem_6_8 hb (monotone_id.monotoneOn _)
    intro t ht
    have := ht.1
    apply ContinuousAt.continuousWithinAt
    unfold v
    fun_prop (disch := positivity)
  have E := theorem_6_21 K (fun y hy => (D y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => D y hy.1.le)
  have U := theorem_6_12_b K (H b hb) (fun t ht => A t ht.1)
  have J : log (1+b)/2 ≤ u b := le_add_of_nonneg_right
    (div_nonneg (by linarith [Real.neg_one_le_sin (2*b)]) (by positivity))
  have W : u b-u 0 < L+1 := E.symm.trans_lt (U.trans_lt hB)
  change 2*(L+1+u 0) < log (1+b) at hl
  linarith
noncomputable abbrev CosineIntegralFailsAbsoluteConvergence := @exercise_6_9_not_absolute

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
