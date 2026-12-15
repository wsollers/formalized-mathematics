import Bartle.RealAnalysis.Chapter08.Oscillators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Real Filter Topology Chapter06 Chapter07
variable {x A : ℝ} {f : ℝ → ℝ} {n m : ℕ}

abbrev ch := EvenSection 1
abbrev sh := OddSection 1
theorem exercise_8_4_6_sections (p : 1 ≤ n) (x : ℝ) :
    ch 1 x = 1 ∧ sh 1 x = x ∧ sh n x = J (ch n) 0 x ∧ ch (n+1) x = 1+J (sh n) 0 x := by
  simpa [ch,sh] using sectionIntegral 1 n p x
abbrev HyperbolicIntegrationRecursion := @exercise_8_4_6_sections

theorem hint_8_4_6_counterexample : |(0:ℝ)| ≤ 0 ∧ 2*(0:ℝ) < 1 ∧ (1:ℕ) < 2 ∧
    ¬ |ch 2 0-ch 1 0| < mon (2*1) 0 * (16/15) := by
  norm_num [mon,ch,EvenSection,p259_l30,Finset.sum_range_succ]
abbrev DegenerateHyperbolicRadius := @hint_8_4_6_counterexample

theorem hint_8_4_6_corrected (p : 0 < A) (q : |x| ≤ A) (l : 2*A < n) (h : n < m) :
    |ch m x-ch n x| < mon (2*n) A * (16/15) := evenDiff abs_one p q l h
abbrev HyperbolicEvenTail := @hint_8_4_6_corrected

theorem exercise_8_4_6_limits (p : 0 < A) :
    UniformLimit ch cosh (Icc (-A) A) ∧ UniformLimit sh sinh (Icc (-A) A) ∧
    Pointwise ch cosh univ ∧ Pointwise sh sinh univ :=
  parityLimits abs_one p (fun x => by simpa [mon] using hasSum_cosh x)
    (fun x => by simpa [mon] using hasSum_sinh x)
abbrev HyperbolicCompactLimits := @exercise_8_4_6_limits

lemma localTransfer {F G : Family} {u v : ℝ → ℝ} (p : 0 < A)
    (U : UniformLimit F u (Icc (-A) A)) (V : UniformLimit G v (Icc (-A) A))
    (D : ∀ n ≥ 1, ∀ t, HasDerivAt (F n) (G n t) t)
    (q : |x| < A) : HasDerivAt u (v x) x := by
  have i : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith,p.le⟩
  obtain ⟨w,L,_,H⟩ := theorem_8_2_3 ordConnected_Icc (Metric.isBounded_Icc _ _) i (U.tendsto_at i)
    (fun n h t _ => (D n h t).hasDerivWithinAt) V
  have I := Icc_mem_nhds (abs_lt.mp q).1 (abs_lt.mp q).2
  apply ((H x (mem_of_mem_nhds I)).hasDerivAt I).congr_of_eventuallyEq
  filter_upwards [I] with t ht
  exact tendsto_nhds_unique (U.tendsto_at ht) (L.tendsto_at ht)

theorem exercise_8_4_6_derivatives (x : ℝ) :
    HasDerivAt cosh (sinh x) x ∧ HasDerivAt sinh (cosh x) x := by
  obtain ⟨c,d,_⟩ := exercise_8_4_6_limits (show 0 < |x|+1 by positivity)
  have q : |x| < |x|+1 := by linarith
  refine ⟨localTransfer (by positivity) (c.seq_tendstoUniformlyOn (fun n => n+1)
    (tendsto_add_atTop_nat 1)) d (fun n _ t => ?_) q,
    localTransfer (by positivity) d c (fun n _ t => (p259_l28 1 n t).1) q⟩
  simpa only [one_mul] using (p259_l28 1 n t).2
abbrev HyperbolicDerivativeInterchange := @exercise_8_4_6_derivatives

theorem exercise_8_4_6 : oscillator 1 cosh ∧ oscillator 1 sinh ∧
    cosh 0 = 1 ∧ deriv cosh 0 = 0 ∧ sinh 0 = 0 ∧ deriv sinh 0 = 1 := by
  have d (x) := (exercise_8_4_6_derivatives x).1
  have e (x) := (exercise_8_4_6_derivatives x).2
  exact ⟨oscOf d (fun x => by simpa using e x),oscOf e (fun x => by simpa using d x),
    cosh_zero,by simp [(d 0).deriv],sinh_zero,by simp [(e 0).deriv]⟩
abbrev HyperbolicInitialData := @exercise_8_4_6

abbrev p264_l11 := (Real.cosh,Real.sinh)
abbrev HyperbolicCosineAndSine := @p264_l11
theorem exercise_8_4_7 (n : ℕ) (x : ℝ) :
    Differentiable ℝ (iteratedDeriv n cosh) ∧ Differentiable ℝ (iteratedDeriv n sinh) ∧
    cosh x ^ 2 - sinh x ^ 2 = 1 :=
  ⟨ContDiff.differentiable_iteratedDeriv n (contDiff_cosh (n := ⊤)) (by simp),
    ContDiff.differentiable_iteratedDeriv n (contDiff_sinh (n := ⊤)) (by simp),
    cosh_sq_sub_sinh_sq _⟩
abbrev HyperbolicSmoothnessAndInvariant := @exercise_8_4_7

theorem hint_8_4_7 (x : ℝ) : HasDerivAt (fun t => cosh t^2-sinh t^2) 0 x := by
  simp_rw [cosh_sq_sub_sinh_sq]; exact hasDerivAt_const _ _
abbrev HyperbolicInvariantDerivative := @hint_8_4_7

theorem exercise_8_4_7_unique (h : oscillator 1 f) :
    (f 0 = 1 → deriv f 0 = 0 → f = cosh) ∧ (f 0 = 0 → deriv f 0 = 1 → f = sinh) := by
  obtain ⟨a,b,c,d,e,k⟩ := exercise_8_4_6
  exact ⟨fun u v => oscUnique abs_one h a (u.trans c.symm) (v.trans d.symm),
    fun u v => oscUnique abs_one h b (u.trans e.symm) (v.trans k.symm)⟩
abbrev HyperbolicInitialDataUnique := @exercise_8_4_7_unique

theorem hint_8_4_8 (h : oscillator 1 f) :
    let g := fun t => f 0*cosh t+deriv f 0*sinh t
    oscillator 1 g ∧ g 0 = f 0 ∧ deriv g 0 = deriv f 0 ∧
      oscillator 1 (f-g) ∧ (f-g) 0 = 0 ∧ deriv (f-g) 0 = 0 := by
  let g := fun t => f 0*cosh t+deriv f 0*sinh t
  let v := fun t => f 0*sinh t+deriv f 0*cosh t
  have d (x) : HasDerivAt g (v x) x :=
    ((hasDerivAt_cosh x).const_mul _).add ((hasDerivAt_sinh x).const_mul _)
  have k : oscillator 1 g := oscOf d (fun x => by
    rw [one_mul]; exact ((hasDerivAt_sinh x).const_mul _).add ((hasDerivAt_cosh x).const_mul _))
  have a : g 0 = f 0 := by simp [g]
  have b : deriv g 0 = deriv f 0 := by rw [(d 0).deriv]; simp [v]
  have u := p261_l03 h k a.symm b.symm
  exact ⟨k,a,b,u.1,u.2 0,u.2 1⟩
abbrev HyperbolicMatchingData := @hint_8_4_8

theorem exercise_8_4_8 (h : oscillator 1 f) :
    ∃ a b : ℝ, a = f 0 ∧ b = deriv f 0 ∧ ∀ t, f t = a*cosh t+b*sinh t := by
  obtain ⟨k,u,v,_⟩ := hint_8_4_8 h
  exact ⟨_,_,rfl,rfl,congrFun (oscUnique abs_one h k u.symm v.symm)⟩
abbrev AllHyperbolicSolutions := @exercise_8_4_8

theorem exercise_8_4_8_exponentials (x : ℝ) :
    oscillator 1 exp ∧ oscillator 1 (fun t => exp (-t)) ∧
    exp x = cosh x+sinh x ∧ exp (-x) = cosh x-sinh x ∧
    cosh x = (exp x+exp (-x))/2 ∧ sinh x = (exp x-exp (-x))/2 := by
  have d (t : ℝ) : HasDerivAt (fun y => exp (-y)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have a : oscillator 1 exp := oscOf (v := exp) hasDerivAt_exp
    (fun t => by simpa using hasDerivAt_exp t)
  have b : oscillator 1 (fun t => exp (-t)) :=
    oscOf (v := fun t => -exp (-t)) d (fun t => by simpa [Pi.neg_def] using (d t).neg)
  obtain ⟨_,_,rfl,rfl,u⟩ := exercise_8_4_8 a
  obtain ⟨_,_,rfl,rfl,v⟩ := exercise_8_4_8 b
  have U : exp x = cosh x+sinh x := by simpa [(hasDerivAt_exp 0).deriv] using u x
  have V : exp (-x) = cosh x-sinh x := by simpa [(d 0).deriv,sub_eq_add_neg] using v x
  exact ⟨a,b,U,V,by linarith,by linarith⟩
abbrev HyperbolicFunctionsFromExponentials := @exercise_8_4_8_exponentials

theorem hint_8_4_9 : oscillator 1 (fun t => cosh (-t)) ∧ cosh (-0) = 1 ∧
    deriv (fun t => cosh (-t)) 0 = 0 := by
  have d (t : ℝ) : HasDerivAt (fun y => cosh (-y)) (-sinh (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.cosh
  exact ⟨oscOf (v := fun t => -sinh (-t)) d (fun t => by
    simpa [Pi.neg_def] using (hasDerivAt_id' t).neg.sinh.neg),by simp,by simp [(d 0).deriv]⟩
abbrev ReflectedHyperbolicCosine := @hint_8_4_9

theorem exercise_8_4_9 (x y : ℝ) : cosh (-x) = cosh x ∧ sinh (-x) = -sinh x ∧
    cosh (x+y) = cosh x*cosh y+sinh x*sinh y ∧ sinh (x+y) = sinh x*cosh y+cosh x*sinh y :=
  ⟨cosh_neg _,sinh_neg _,cosh_add _ _,sinh_add _ _⟩
abbrev HyperbolicParityAndAddition := @exercise_8_4_9

theorem exercise_8_4_10 : (∀ x, 1 ≤ cosh x) ∧ StrictMonoOn cosh (Ioi 0) ∧
    StrictMonoOn sinh (Ioi 0) ∧ Tendsto cosh atTop atTop ∧ Tendsto sinh atTop atTop := by
  refine ⟨one_le_cosh,cosh_strictMonoOn.mono Ioi_subset_Ici_self,
    sinh_strictMono.strictMonoOn _,tendsto_atTop.2 fun b => ?_,tendsto_atTop.2 fun b => ?_⟩
  · filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (2*b))] with t ht
    rw [cosh_eq]; linarith [exp_pos (-t)]
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (2*b+1)),
    eventually_ge_atTop (0:ℝ)] with t ht p
  have u : exp (-t) ≤ 1 := by simpa using exp_le_exp.mpr (neg_nonpos.mpr p)
  rw [(exercise_8_4_8_exponentials t).2.2.2.2.2]
  linarith
abbrev HyperbolicOrderAndGrowth := @exercise_8_4_10

end
end Bartle.RealAnalysis.Chapter08
