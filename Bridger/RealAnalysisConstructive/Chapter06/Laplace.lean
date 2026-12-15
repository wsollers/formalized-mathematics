import Bridger.RealAnalysisConstructive.Chapter06.Gamma

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05 MeasureTheory
variable {h : ℝ → ℝ} {a b x k K M : ℝ}

abbrev exercise_6_5_7_a_counterexample := @exercise_5_3_13_a_counterexample
abbrev exercise_6_5_7_a_corrected := @exercise_5_3_13_a_corrected
abbrev exercise_6_5_7_b := @exercise_5_3_13_b
abbrev p235_l52 := @exercise_5_3_13_c

lemma jointCompact {f : ℝ → ℝ → ℝ} (w : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2)
    (Icc a b ×ˢ Icc k K)) : Joint f (Icc a b) (Icc k K) := by
  intro e p
  obtain ⟨d,q,t⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous w) e p
  refine ⟨d,q,fun x i y j u r s l h m => ?_⟩
  simpa only [Real.dist_eq] using @t (y,s) ⟨j,l⟩ (x,u) ⟨i,r⟩ (by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]; exact ⟨h,m⟩)

theorem exercise_6_5_7_c (u : LocalUC h (Ici 0)) (v : ExponentialBound h k K) (o : k < a) :
    ∃ F G, (∀ x ∈ Icc a b, LaplaceValue h x (F x) ∧
      LaplaceValue (fun t => -t*h t) x (G x)) ∧ UC F (Icc a b) ∧ UD F G (Icc a b) := by
  let g := laplaceKernel (fun t => -t*h t)
  let B := fun t => t*exp (-a*t)*|h t|
  have V : LocalUC (fun t => -t*h t) (Ici 0) := fun _ i _ j =>
    contUC (continuousOn_id.neg.mul (ucCont (u i j)))
  have A : LocalUC B (Ici 0) := fun _ i _ j =>
    contUC (ContinuousOn.mul (by fun_prop) (ucCont (u i j)).abs)
  have D : AtRight B 0 := by
    let r := (k-a)/2
    have n : r < 0 := by unfold r; linarith
    have L := localOfCont ordConnected_Ici
      (show ContinuousOn (fun t => exp (r*t)) (Ici 0) by fun_prop)
    refine dominatedEventually A L ?_ ⟨_,upperOfIntegrable L (integrableOn_exp_mul_Ioi n _)⟩
    have W := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-r) (by linarith)).eventually
      (gt_mem_nhds zero_lt_one)
    filter_upwards [W,eventually_gt_atTop K] with t i j
    have q := v.2.1.trans j
    simp only [rpow_one,neg_neg] at i
    rw [abs_of_nonneg (show 0 ≤ B t by unfold B; positivity)]
    calc
      _ ≤ t*exp (-a*t)*exp (k*t) := mul_le_mul_of_nonneg_left (v.2.2 _ j) (by positivity)
      _ = t*exp (r*t)*exp (r*t) := by rw [mul_assoc,mul_assoc,← exp_add,← exp_add]; unfold r; ring_nf
      _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le i.le
  have J {f} (r : LocalUC f (Ici 0)) (M : ℝ) (p : 0 ≤ M) :
      Joint (laplaceKernel f) (Icc a b) (Icc 0 M) := by
    apply jointCompact
    exact ContinuousOn.mul (by fun_prop) ((ucCont (r (mem_Ici.mpr le_rfl) p)).comp continuous_snd.continuousOn
      (fun _ z => z.2))
  have T : PartialD (laplaceKernel h) g (Icc a b) (Ici 0) := by
    intro t _
    apply compactD _ (by unfold g laplaceKernel; fun_prop)
    intro y _
    apply ((((hasDerivAt_id' y).neg.mul_const t).exp).mul_const (h t)).congr_deriv
    dsimp [g,laplaceKernel]
    ring
  have R (x) (i : x ∈ Icc a b) (t) (j : t ≥ 0) : |g x t| ≤ B t := by
    unfold g B laplaceKernel
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_neg,abs_of_nonneg j,← mul_assoc,mul_comm _ t]
    gcongr; nlinarith [i.1]
  choose! F H using fun x (i : x ∈ Icc a b) =>
    (exercise_5_3_13_a_corrected u v (o.trans_le i.1)).2
  obtain ⟨G,W,U⟩ := proposition_6_5_18_corrected ordConnected_Icc (J u) T (J V) A R D H
  have L {f} (r : LocalUC f (Ici 0)) (x) : LocalUC (laplaceKernel f x) (Ici 0) :=
    fun _ i _ j => contUC (ContinuousOn.mul (by fun_prop) (ucCont (r i j)))
  exact ⟨F,G,fun x i => ⟨rayFromClosed (L u x) (H x i),rayFromClosed (L V x) (W x i)⟩,
    contUC (continuousD U),U⟩

def Growth (f : ℝ → ℝ) := ∃ k K, ExponentialBound f k K

theorem exercise_6_5_7_d_growth (k : ℝ) : Growth (fun _ => 1) ∧ Growth id ∧ Growth (fun t => t^k) ∧
    Growth (fun t => exp (k*t)) ∧ Growth (fun t => sin (k*t)) ∧ Growth (fun t => cos (k*t)) ∧
    Growth (fun t => sinh (k*t)) ∧ Growth (fun t => cosh (k*t)) := by
  have W {f : ℝ → ℝ} (l : ∀ t > 1, |f t| ≤ exp ((|k|+1)*t)) : Growth f :=
    ⟨_,1,by positivity,one_pos,l⟩
  have A (t : ℝ) (j : 1 < t) : exp (k*t) ≤ exp ((|k|+1)*t) ∧ exp (-(k*t)) ≤ exp ((|k|+1)*t) :=
    ⟨exp_le_exp.mpr (by nlinarith [le_abs_self k]),exp_le_exp.mpr (by nlinarith [neg_le_abs k])⟩
  obtain ⟨M,L⟩ := eventually_atTop.mp (p197_l50 k)
  refine ⟨⟨1,1,(exercise_5_3_13_c one_pos).1⟩,⟨1,1,one_pos,one_pos,?_⟩,
    ⟨1/2,max M 1,by norm_num,lt_max_of_lt_right one_pos,?_⟩,W ?_,W ?_,W ?_,W ?_,W ?_⟩
  · intro t i; rw [id_eq,abs_of_pos (by linarith),one_mul]; linarith [add_one_le_exp t]
  · intro t i
    rw [abs_of_pos (rpow_pos_of_pos (by linarith [(max_lt_iff.mp i).2]) _),one_div,inv_mul_eq_div]
    exact (L t (max_lt_iff.mp i).1.le).le
  · intro t i; rw [abs_of_pos (exp_pos _)]; exact (A t i).1
  · intro t i; exact (abs_sin_le_one _).trans (one_le_exp (mul_nonneg (by positivity) (zero_lt_one.trans i).le))
  · intro t i; exact (abs_cos_le_one _).trans (one_le_exp (mul_nonneg (by positivity) (zero_lt_one.trans i).le))
  · intro t i; rw [sinh_eq,abs_le]
    constructor <;> linarith [(A t i).1,(A t i).2,exp_pos (k*t),exp_pos (-(k*t))]
  · intro t i; rw [cosh_eq,abs_of_pos (by positivity)]; linarith [(A t i).1,(A t i).2]

theorem exercise_6_5_7_d_power_corrected (q : -1 < a) (p : 0 < x) :
    LaplaceValue (fun t => t^a) x (Gamma (a+1)/x^(a+1)) := by
  let f := laplaceKernel (fun t => t^a) x
  have U : LocalUC f (Ioi 0) := fun _ i _ _ => contUC
    (ContinuousOn.mul (by fun_prop) (continuousOn_id.rpow_const fun t j =>
      .inl (show 0 < t from (mem_Ioi.mp i).trans_le j.1).ne'))
  have I : IntegrableOn f (Ioi 0) := by
    change IntegrableOn (fun t : ℝ => exp (-x*t)*t^a) (Ioi 0)
    simpa [mul_comm,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow q (le_refl (1:ℝ)) p
  have J := I.mono_set (Ioi_subset_Ioi zero_le_one)
  have R := upperOfIntegrable (localRestrict U
    (show Ici 1 ⊆ Ioi (0:ℝ) from fun _ i => mem_Ioi.mpr (zero_lt_one.trans_le i))) J
  refine ⟨U,1,one_pos,_,_,startsOfIntegrable one_pos U I,R,?_⟩
  rw [intervalIntegral.integral_interval_add_Ioi I J]
  have H := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < a+1 by linarith) p
  rw [div_rpow zero_le_one p.le,one_rpow] at H
  simpa [f,laplaceKernel,neg_mul,mul_comm,div_eq_mul_inv] using H.symm

theorem exercise_6_5_7_d_power_counterexample (L : ℝ) :
    (0:ℝ) < 1 ∧ ¬ LaplaceValue (fun t => t^(-2:ℝ)) 1 L := by
  have H : (fun t : ℝ => t^(-2:ℝ)) = invSq := by
    ext t
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,rpow_intCast]
    simp [invSq,one_div] <;> rfl
  rw [H]
  exact ⟨one_pos,exercise_5_3_13_a_counterexample.2 _ _⟩

theorem exercise_6_5_7_d_one (p : 0 < x) : LaplaceValue (fun _ => 1) x (1/x) := by
  simpa [Gamma_one] using exercise_6_5_7_d_power_corrected (a := 0) (by norm_num) p

theorem exercise_6_5_7_d_linear (p : 0 < x) : LaplaceValue id x (1/x^2) := by
  change LaplaceValue (fun t => t) x (1/x^2)
  simpa [show (1:ℝ)+1 = 2 by norm_num,Gamma_two,rpow_two,id_def] using
    exercise_6_5_7_d_power_corrected (a := 1) (by norm_num) p

lemma expTail (o : a < x) : Upper (fun t => exp ((a-x)*t)) 0 (1/(x-a)) := by
  have T := upperOfIntegrable (localOfCont ordConnected_Ici
    (show ContinuousOn (fun t => exp ((a-x)*t)) (Ici 0) by fun_prop))
    (integrableOn_exp_mul_Ioi (sub_neg.mpr o) 0)
  rw [integral_exp_mul_Ioi (sub_neg.mpr o)] at T
  simpa only [mul_zero,exp_zero,show -1 / (a-x) = 1/(x-a) by rw [← neg_sub x a,neg_div_neg_eq]] using T

theorem exercise_6_5_7_d_exp (o : a < x) : LaplaceValue (fun t => exp (a*t)) x (1/(x-a)) := by
  apply rayFromClosed (fun _ _ _ _ => contUC (by unfold laplaceKernel; fun_prop))
  rw [show laplaceKernel (fun t => exp (a*t)) x = (fun t => exp ((a-x)*t)) by
    ext; unfold laplaceKernel; rw [← exp_add]; ring_nf]
  exact expTail o

def damp (x k t : ℝ) := exp (-x*t)*sin (k*t)
def dampCos (x k t : ℝ) := exp (-x*t)*cos (k*t)

theorem p236_l29 (x k : ℝ) (o : 0 ≤ M) :
    k*area (dampCos x k) 0 M = damp x k M+x*area (damp x k) 0 M ∧
    -k*area (damp x k) 0 M = dampCos x k M-1+x*area (dampCos x k) 0 M := by
  have A : UD (fun t => exp (-x*t)) (fun t => -x*exp (-x*t)) (Icc 0 M) := by
    apply compactD _ (by fun_prop)
    intro t _; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-x)).exp
  have B : UD (fun t => sin (k*t)) (fun t => k*cos (k*t)) (Icc 0 M) := by
    apply compactD _ (by fun_prop)
    intro t _; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul k).sin
  have C : UD (fun t => cos (k*t)) (fun t => -k*sin (k*t)) (Icc 0 M) := by
    apply compactD _ (by fun_prop)
    intro t _; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul k).cos
  have U : ContinuousOn (damp x k) (Icc 0 M) := by unfold damp; fun_prop
  have V : ContinuousOn (dampCos x k) (Icc 0 M) := by unfold dampCos; fun_prop
  have P := proposition_6_5_3 o A B
  have Q := proposition_6_5_3 o A C
  rw [show (fun t => exp (-x*t)*(k*cos (k*t))) = (fun t => k*dampCos x k t) by ext; unfold dampCos; ring,
    areaScale o V,show (fun t => -x*exp (-x*t)*sin (k*t)) = (fun t => -x*damp x k t) by ext; unfold damp; ring,
    areaScale o U] at P
  rw [show (fun t => exp (-x*t)*(-k*sin (k*t))) = (fun t => -k*damp x k t) by ext; unfold damp; ring,
    areaScale o U,show (fun t => -x*exp (-x*t)*cos (k*t)) = (fun t => -x*dampCos x k t) by ext; unfold dampCos; ring,
    areaScale o V] at Q
  simp only [mul_zero,exp_zero,sin_zero,cos_zero,one_mul] at P Q
  unfold damp dampCos at *
  constructor <;> linarith

lemma vanishDamp (p : 0 < x) (w : ∀ t, |h t| ≤ 1) :
    Tendsto (fun t => exp (-x*t)*h t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun t => ?_)
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (w t)

theorem exercise_6_5_7_d_trig (p : 0 < x) (k : ℝ) :
    LaplaceValue (fun t => sin (k*t)) x (k/(x^2+k^2)) ∧
    LaplaceValue (fun t => cos (k*t)) x (x/(x^2+k^2)) := by
  have A : Tendsto (damp x k) atTop (𝓝 0) := vanishDamp p (fun _ => abs_sin_le_one _)
  have B : Tendsto (dampCos x k) atTop (𝓝 0) := vanishDamp p (fun _ => abs_cos_le_one _)
  have R : 0 < x^2+k^2 := by positivity
  constructor
  · apply rayFromClosed (fun _ _ _ _ => contUC (by unfold laplaceKernel; fun_prop))
    have U := (((B.const_sub 1).const_mul k).sub (A.const_mul x)).div_const (x^2+k^2)
    simp only [sub_zero,mul_one,mul_zero] at U
    apply U.congr'
    filter_upwards [eventually_ge_atTop 0] with t i
    obtain ⟨P,Q⟩ := p236_l29 x k i
    change _ = area (damp x k) 0 t
    field_simp; linear_combination x*P+k*Q
  · apply rayFromClosed (fun _ _ _ _ => contUC (by unfold laplaceKernel; fun_prop))
    have U := (((B.const_sub 1).const_mul x).add (A.const_mul k)).div_const (x^2+k^2)
    simp only [sub_zero,mul_one,mul_zero,add_zero] at U
    apply U.congr'
    filter_upwards [eventually_ge_atTop 0] with t i
    obtain ⟨P,Q⟩ := p236_l29 x k i
    change _ = area (dampCos x k) 0 t
    field_simp; linear_combination -k*P+x*Q

theorem exercise_6_5_7_d_hyp (o : |k| < x) :
    LaplaceValue (fun t => sinh (k*t)) x (k/(x^2-k^2)) ∧
    LaplaceValue (fun t => cosh (k*t)) x (x/(x^2-k^2)) := by
  have p := (le_abs_self k).trans_lt o
  have q := (neg_le_abs k).trans_lt o
  have A (r : ℝ) := proposition_5_3_17_upper
    (localOfCont ordConnected_Ici (show ContinuousOn (fun t => exp ((k-x)*t)) (Ici 0) by fun_prop))
    (localOfCont ordConnected_Ici (show ContinuousOn (fun t => exp ((-k-x)*t)) (Ici 0) by fun_prop))
    (expTail p) (expTail q) (1/2) r
  have L : x^2-k^2 = (x-k)*(x- -k) := by ring
  have := sub_pos.mpr p
  have := sub_pos.mpr q
  constructor
  · apply rayFromClosed (fun _ _ _ _ => contUC (by unfold laplaceKernel; fun_prop))
    convert A (-1/2) using 1
    · ext; unfold laplaceKernel lin; dsimp only; rw [sinh_eq,sub_mul,sub_mul,exp_sub,exp_sub,neg_mul,exp_neg,neg_mul,exp_neg]; field_simp <;> ring
    · rw [L]; field_simp <;> ring
  · apply rayFromClosed (fun _ _ _ _ => contUC (by unfold laplaceKernel; fun_prop))
    convert A (1/2) using 1
    · ext; unfold laplaceKernel lin; dsimp only; rw [cosh_eq,sub_mul,sub_mul,exp_sub,exp_sub,neg_mul,exp_neg,neg_mul,exp_neg]; field_simp <;> ring
    · rw [L]; field_simp <;> ring

abbrev LaplaceOriginObstruction := @exercise_6_5_7_a_counterexample
abbrev LaplaceAbsoluteConvergence := @exercise_6_5_7_a_corrected
abbrev LaplaceRightRay := @exercise_6_5_7_b
abbrev LaplaceDomainSharpness := @p235_l52
abbrev LaplaceParameterRegularity := @exercise_6_5_7_c
abbrev LaplaceTableGrowth := @exercise_6_5_7_d_growth
abbrev LaplacePower := @exercise_6_5_7_d_power_corrected
abbrev LaplacePowerPole := @exercise_6_5_7_d_power_counterexample
abbrev LaplaceConstant := @exercise_6_5_7_d_one
abbrev LaplaceIdentity := @exercise_6_5_7_d_linear
abbrev LaplaceExponential := @exercise_6_5_7_d_exp
abbrev LaplaceTrigonometricParts := @p236_l29
abbrev LaplaceSineCosine := @exercise_6_5_7_d_trig
abbrev LaplaceHyperbolic := @exercise_6_5_7_d_hyp

end
end Bridger.RealAnalysisConstructive.Chapter06
