import Bartle.RealAnalysis.Chapter10.Waves
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {f g : ℝ → ℝ} {r : ℝ}

theorem connect (H : G f 0 1) (T : Ray f 1) : Ray f 0 := (splitRay zero_lt_one).mpr ⟨H,T⟩
theorem compactPart (C : ContinuousOn f (Icc 0 1)) : G f 0 1 := p289_l36 zero_lt_one (.inr (.inl C))

theorem poleTest (H : Ray f 0) (B : ∀ x ≥ 1, 1/x ≤ f x) : False := by
  have K := ((splitRay zero_lt_one).mp H).2
  have L := rayNonneg K.choose_spec fun t i => (one_div_nonneg.mpr (zero_le_one.trans i)).trans (B t i)
  exact exercise_10_3_6 (rayCompare (by fun_prop) L (f := fun x => 1/x) fun t i => by
    rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans i))] <;> exact B _ i.le).1

theorem exercise_10_3_16_a : Ray (fun x => log x/(x^2+1)) 0 := by
  apply connect
  · apply (dominated (by fun_prop) (logL.scale (-1)) ?_).1; intro x i
    rw [abs_div,abs_of_neg (log_neg i.1 i.2),abs_of_pos (by positivity : 0 < x^2+1),neg_one_mul]
    exact div_le_self (by linarith [log_neg i.1 i.2]) (by nlinarith)
  have H := rayNonneg (exercise_10_3_12_b (by norm_num : (1:ℝ)<2)) fun t i =>
    mul_nonneg (rpow_nonneg (zero_le_one.trans i) _) (log_nonneg i)
  apply (rayCompare (by fun_prop) H ?_).1; intro x i; have p := zero_lt_one.trans i
  rw [abs_of_nonneg (div_nonneg (log_nonneg i.le) (by positivity)),rpow_neg p.le,rpow_two,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (log_nonneg i.le) (by positivity) (by linarith)

theorem exercise_10_3_16_b : ¬ Ray (fun x => log x/√(x^2+1)) 0 := by
  intro H
  have R := ((splitRay zero_lt_one).mp H).2
  have A := example_10_3_3_a (R.choose_spec.scale 2) (rayFromInt
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one).const_mul (exp 1)))
  have B (x : ℝ) (i : 1 ≤ x) : 1/x ≤ 2*(log x/√(x^2+1))+exp 1*x^(-2:ℝ) := by
    have p := zero_lt_one.trans_le (show 1 ≤ x from i); have q := log_nonneg i
    rcases le_total (exp 1) x with j|j
    · apply le_add_of_le_of_nonneg _ (by positivity); rw [← mul_div_assoc,div_le_div_iff₀ p (by positivity)]
      have h := log_le_log (exp_pos _) j; rw [log_exp] at h
      nlinarith [sqrt_le_iff.mpr (show 0 ≤ 2*x ∧ x^2+1 ≤ (2*x)^2 by constructor <;> nlinarith)]
    apply le_add_of_nonneg_of_le (by positivity); rw [rpow_neg p.le,rpow_two,← div_eq_mul_inv]
    field_simp; nlinarith
  have L := rayNonneg A fun x i => (one_div_nonneg.mpr (zero_le_one.trans i)).trans (B x i)
  exact exercise_10_3_6 (rayCompare (by fun_prop) L (f := fun x => 1/x) fun t i => by
    rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans i))]; exact B _ i.le).1

theorem exercise_10_3_16_c : ¬ Ray (fun x => 1/(x*(x+1))) 0 := by
  intro H; apply noReciprocalBound ((H.prefix _ zero_lt_one).scale 2); intro x i
  rcases i.1.eq_or_lt with rfl|p
  · norm_num
  rw [← mul_div_assoc,div_le_div_iff₀ p (by positivity)]; nlinarith [i.2]

theorem exercise_10_3_16_d : Ray (fun x => x/(x+1)^3) 0 := by
  apply connect (compactPart (by fun_prop (disch := intro x i; have := i.1; positivity)))
  apply (exercise_10_3_7 (M := 1) (by fun_prop (disch := intro x i; have : 1 ≤ x := i; positivity)) ?_).1
  intro x i; have p := zero_lt_one.trans_le (show 1 ≤ x from i); rw [abs_of_pos (by positivity : 0 < x/(x+1)^3)]
  field_simp; nlinarith [sq_nonneg x]

theorem exercise_10_3_16_e : ¬ Ray (fun x => 1/(1+x^3)^((1:ℝ)/3)) 0 := by
  intro H; apply poleTest ⟨_,H.choose_spec.scale 2⟩; intro x i
  have p := zero_lt_one.trans_le (show 1 ≤ x from i); rw [← mul_div_assoc,div_le_div_iff₀ p (by positivity),one_mul,mul_one]
  have W : 1+x^3 ≤ (2*x)^3 := by nlinarith [pow_le_pow_left₀ zero_le_one i 3]
  apply le_trans (rpow_le_rpow (by positivity) W (by norm_num))
  rw [← rpow_natCast,← rpow_mul (by positivity)]; norm_num

abbrev filterPower (x : ℝ) := 1/(x^((3:ℝ)/2)+1)
theorem filterLeb : RayLeb filterPower 1 := by
  apply rayCompare (by unfold filterPower; fun_prop) (rayBridge.mpr (integrableOn_Ioi_rpow_of_lt
    (by norm_num : -((3:ℝ)/2)< -1) zero_lt_one))
  intro x i; have p := zero_lt_one.trans i; unfold filterPower
  rw [abs_of_pos (by positivity : 0 < 1/(x^((3:ℝ)/2)+1)),rpow_neg p.le,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem exercise_10_3_16_f : Ray (fun x => arctan x/(x^((3:ℝ)/2)+1)) 0 := by
  apply connect (compactPart (continuous_arctan.continuousOn.div (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).add (continuous_const (y := (1:ℝ)))).continuousOn) (fun x i => ne_of_gt (add_pos_of_nonneg_of_pos (rpow_nonneg i.1 (3/2)) zero_lt_one))))
  apply (rayCompare (by fun_prop) (rayBridge.mpr ((rayBridge.mp filterLeb).const_mul (π/2))) ?_).1
  intro x i; have p := zero_lt_one.trans i; unfold filterPower
  have hd := (add_pos_of_nonneg_of_pos (rpow_nonneg p.le (3/2)) zero_lt_one).le
  simp only [Pi.div_apply,Pi.add_apply]; rw [abs_of_nonneg (div_nonneg (arctan_nonneg.mpr p.le) hd),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (arctan_lt_pi_div_two _).le hd

theorem exercise_10_3_17_a : ¬ Ray sin 0 ∧ (∀ M : ℝ, ∃ x > 0, M < 1/x) ∧ Ray sinc 0 := by
  refine ⟨noSin,fun M => ?_,connect (compactPart continuous_sinc.continuousOn) ?_⟩
  · exact ⟨_,one_div_pos.mpr (by positivity : (0:ℝ)< |M|+1),by rw [one_div_one_div]; linarith [le_abs_self M]⟩
  have A := ((splitRay zero_lt_one).mp exercise_10_3_14).2
  apply (p313_l25 (g := fun x => 1/√x) A (.inr (fun x i y _ j => one_div_le_one_div_of_le
    (sqrt_pos.mpr (zero_lt_one.trans_le i)) (sqrt_le_sqrt j))) ⟨1,fun x i => by
      have q := sqrt_pos.mpr (zero_lt_one.trans_le i)
      rw [abs_of_pos (one_div_pos.mpr q)]; exact (div_le_one q).mpr (one_le_sqrt.mpr i)⟩).congr
  intro x i; have p := zero_lt_one.trans_le (show 1 ≤ x from i); rw [sinc_of_ne_zero p.ne']; have z := sqrt_pos.mpr p
  field_simp; rw [sq_sqrt p.le]; ring

theorem exercise_10_3_17_b : Ray (fun t => t/(t+1)*sin (t^2)) 0 := by
  apply (p313_l25 (g := fun t => t/(t+1)) exercise_10_3_15 (.inl ?_) ⟨1,?_⟩).congr (fun _ _ => mul_comm ..)
  · intro x i y j k; rw [div_le_div_iff₀ (by linarith [show 0 ≤ x from i]) (by linarith [show 0 ≤ y from j])]; nlinarith
  intro x i; rw [abs_of_nonneg (by positivity : 0 ≤ x/(x+1)),div_le_iff₀ (by positivity)]; linarith

theorem exercise_10_3_17_c : Ray (fun x => x^(-(3:ℝ)/2)*(x+1)*sin x) 0 := by
  apply connect
  · apply (dominated (by fun_prop) (rootL.scale 2) ?_).1; intro x i
    have p := i.1; rw [show -(3:ℝ)/2 = -(3/2) by ring,rpow_neg p.le,threeHalves p,abs_mul,
      abs_of_pos (by positivity : 0 < (x*√x)⁻¹*(x+1))]
    apply le_trans (mul_le_mul_of_nonneg_left (((abs_sin_le_abs (x := x))).trans_eq (abs_of_pos p)) (by positivity))
    have z := sqrt_pos.mpr p; field_simp; linarith [i.2]
  have A := ((splitRay zero_lt_one).mp exercise_10_3_14).2
  apply (p313_l25 (g := fun x => (x+1)/x) A (.inr ?_) ⟨2,?_⟩).congr
  · intro x i; have p := zero_lt_one.trans_le (show 1 ≤ x from i); have z := sqrt_pos.mpr p
    dsimp only; rw [show -(3:ℝ)/2 = -(3/2) by ring,rpow_neg p.le,threeHalves p]; field_simp
  · intro x i y j k; rw [div_le_div_iff₀ (zero_lt_one.trans_le j) (zero_lt_one.trans_le i)]; nlinarith
  intro x i; have p := zero_lt_one.trans_le (show 1 ≤ x from i); rw [abs_of_pos (by positivity : 0 < (x+1)/x),div_le_iff₀ p]; linarith

theorem exercise_10_3_17_d : Ray (fun x => arctan x/(x^((3:ℝ)/2)+1)) 0 := by
  have H := connect (compactPart (f := filterPower) (by unfold filterPower; apply continuousOn_const.div (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).add (continuous_const (y := (1:ℝ)))).continuousOn); intro x i; exact ne_of_gt (add_pos_of_nonneg_of_pos (rpow_nonneg i.1 (3/2)) zero_lt_one))) filterLeb.1
  apply (p313_l25 (g := arctan) H (.inl (arctan_strictMono.monotone.monotoneOn _)) ⟨π/2,fun x _ =>
    abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan x],(arctan_lt_pi_div_two x).le⟩⟩).congr
  intro x _; unfold filterPower; ring

theorem reflectInt (h : IntegrableOn f (Ioi 0)) : Integrable (fun x => f |x|) := by
  have A : IntegrableOn f (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr h
  have T : IntegrableOn (fun x => f (-x)) (Iic 0) := by
    simpa [Function.comp_def] using ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr A
  rw [← integrableOn_univ,← (Iic_union_Ici (a := (0:ℝ)))]; apply IntegrableOn.union
  · exact T.congr_fun (fun x i => by rw [abs_of_nonpos i]) measurableSet_Iic
  exact A.congr_fun (fun x i => by rw [abs_of_nonneg i]) measurableSet_Ici

theorem expAbsInt : Integrable (fun x : ℝ => exp (-|x|)) := reflectInt (integrableOn_exp_neg_Ioi 0)
theorem absExpInt : Integrable (fun x : ℝ => |x| * exp (-|x|)) := by
  apply reflectInt (f := fun t => t*exp (-t)); simpa using rayBridge.mp
    (rayNonneg (exercise_10_3_10_b zero_lt_one) fun x i => by positivity)

theorem hint_10_3_20_a : HasRay (fun x => exp (-x)) 0 1 ∧ HasLeft exp 0 1 := by
  exact ⟨by simpa using exercise_10_3_9_b zero_lt_one, by
    simpa using leftFTC (b := 0) countable_empty continuous_exp.continuousOn
      tendsto_exp_atBot (fun x _ _ => hasDerivAt_exp x)⟩

theorem exercise_10_3_20_a : ∃ L, HasLine (fun x => exp (-|x|)) L := ⟨_,lineFromInt expAbsInt⟩
theorem exercise_10_3_20_b : ∃ L, HasLine (fun x => (x-2)*exp (-|x|)) L := by
  have A : Integrable (fun x : ℝ => x*exp (-|x|)) := absExpInt.mono' (by fun_prop)
    (Eventually.of_forall fun x => by simp [abs_mul,abs_of_pos (exp_pos _)])
  exact ⟨_,lineFromInt (by simpa [sub_mul,Pi.sub_def] using A.sub (expAbsInt.const_mul 2))⟩

theorem hint_10_3_20_c {x : ℝ} (h : 1 ≤ |x|) : 0 ≤ exp (-(x^2)) ∧ exp (-(x^2)) ≤ exp (-|x|) :=
  ⟨(exp_pos _).le,exp_le_exp.mpr (by nlinarith [sq_abs x])⟩
theorem exercise_10_3_20_c : ∃ L, HasLine (fun x => exp (-(x^2))) L :=
  ⟨_,lineFromInt (by simpa using integrable_exp_neg_mul_sq zero_lt_one)⟩

theorem exercise_10_3_20_d : ∃ L, HasLine (fun x => 2*x/(exp x-exp (-x))) L := by
  have W (x : ℝ) (p : 0 ≤ x) : |2*x/(exp x-exp (-x))| ≤ 2*(x*exp (-x))+exp (-x) := by
    rcases p.eq_or_lt with rfl|p; simp
    have E := exp_pos x; have A := exp_pos (-x)
    have B := sub_pos.mpr (exp_lt_exp.mpr (show -x < x by linarith))
    rw [abs_of_pos (div_pos (by positivity) B),div_le_iff₀ B]
    have T := add_one_le_exp (2*x); rw [two_mul,exp_add] at T
    rw [exp_neg]; field_simp; nlinarith
  refine ⟨_,lineFromInt (((absExpInt.const_mul 2).add expAbsInt).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_))⟩
  rw [Real.norm_eq_abs]; rcases le_total 0 x with i|i
  · simpa [abs_of_nonneg i] using W x i
  have K := W (-x) (neg_nonneg.mpr i)
  simp only [neg_neg,mul_neg,show exp (-x)-exp x = -(exp x-exp (-x)) by ring, neg_div_neg_eq] at K
  simpa [abs_of_nonpos i] using K

abbrev LogQuadraticTail := @exercise_10_3_16_a
abbrev LogRootQuadraticTail := @exercise_10_3_16_b
abbrev RationalOriginPole := @exercise_10_3_16_c
abbrev RationalCubicTail := @exercise_10_3_16_d
abbrev GaugeCubicRootTail := @exercise_10_3_16_e
abbrev ArctangentPowerTail := @exercise_10_3_16_f
abbrev SincByAbel := @exercise_10_3_17_a
abbrev WeightedFresnelByAbel := @exercise_10_3_17_b
abbrev TwoPowerSineByAbel := @exercise_10_3_17_c
abbrev ArctangentByAbel := @exercise_10_3_17_d
abbrev TwoSidedExponential := @exercise_10_3_20_a
abbrev AffineTwoSidedExponential := @exercise_10_3_20_b
abbrev WholeGaussian := @exercise_10_3_20_c
abbrev HyperbolicQuotient := @exercise_10_3_20_d
abbrev TwoExponentialHalves := @hint_10_3_20_a
abbrev GaussianExponentialTails := @hint_10_3_20_c

end
end Bartle.RealAnalysis.Chapter10
