import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric
open scoped Topology ComplexConjugate

def spike (z : ℂ) := if z = 0 then 0 else exp (-(z^4)⁻¹)

private lemma axes (v : ℂ) (hv : v^4 = 1) : HasLineDerivAt ℝ spike 0 0 v := by
  rw [HasLineDerivAt,hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
  have H : Tendsto (fun t : ℝ => |t|^3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0 : ℝ)).pow 3).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ H
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  have n : v ≠ 0 := by intro e; simp [e] at hv
  have p : 0 < t^4 := by positivity
  have b : Real.exp (-(t^4)⁻¹) ≤ t^4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) p]
    linarith [Real.add_one_le_exp ((t^4)⁻¹)]
  simp [spike,real_smul,h,n,mul_pow,hv,norm_smul,norm_exp,← ofReal_pow,← ofReal_inv]
  calc
    _ ≤ |t|⁻¹ * t^4 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [← show |t|^4 = t^4 by exact (Even.pow_abs (by decide : Even 4) t)]
                field_simp

private lemma bad : ¬ ContinuousAt spike 0 := by
  intro c
  have d : ContinuousAt (fun t : ℝ => spike ((t:ℂ)*(1+I))) 0 :=
    c.comp_of_eq (by fun_prop) (by simp)
  have k : ∀ᶠ (t : ℝ) in 𝓝[≠] (0:ℝ), ‖spike ((t:ℂ)*(1+I))‖ < 1 :=
    (d.norm.eventually (gt_mem_nhds (show ‖spike (((0:ℝ):ℂ)*(1+I))‖ < 1 by simp [spike]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,h⟩ := (k.and self_mem_nhdsWithin).exists
  have e : t ≠ 0 := h
  have n : (1:ℂ)+I ≠ 0 := by intro q; have := congrArg re q; norm_num at this
  have w : ((1:ℂ)+I)^4 = -4 := by apply Complex.ext <;> norm_num [pow_succ]
  have a : ((t:ℂ)*(1+I))^4 = ((t^4 * (-4) : ℝ) : ℂ) := by rw [mul_pow,w]; push_cast; rfl
  rw [spike, if_neg (mul_ne_zero (ofReal_ne_zero.mpr e) n), norm_exp,a,
    ← ofReal_inv,← ofReal_neg,ofReal_re] at ht
  exact ht.not_ge (Real.one_le_exp (neg_nonneg.mpr
    (inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)))))

set_option maxHeartbeats 500000 in
theorem exercise_2_2_4 :
    (∀ z, ∃ a : ℂ, HasLineDerivAt ℝ spike a z 1 ∧ HasLineDerivAt ℝ spike (I*a) z I) ∧
    ¬ContinuousAt spike 0 ∧ ¬DifferentiableAt ℂ spike 0 := by
  refine ⟨fun z => ?_,bad,fun h => bad h.continuousAt⟩
  by_cases hz : z = 0
  · subst z
    exact ⟨0,axes 1 (by simp),by rw [mul_zero]; exact axes I (by norm_num [pow_succ])⟩
  have H : DifferentiableAt ℂ spike z := by
    have k : DifferentiableAt ℂ (fun w : ℂ => exp (-(w^4)⁻¹)) z :=
      by
        have p : DifferentiableAt ℂ (fun w : ℂ => w^4) z := differentiableAt_id.pow 4
        have q : DifferentiableAt ℂ (fun w : ℂ => (w^4)⁻¹) z := p.inv (pow_ne_zero 4 hz)
        exact q.neg.cexp
    apply k.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact if_neg hw
  have d := H.hasDerivAt.complexToReal_fderiv
  exact ⟨deriv spike z, by simpa using d.hasLineDerivAt 1, by simpa [mul_comm] using d.hasLineDerivAt I⟩
abbrev AxisPartialsWithoutContinuity := exercise_2_2_4

theorem p034_l119 :
    let f := (conj : ℂ → ℂ) ∘ spike
    (∀ z, HasLineDerivAt ℝ f (X f z) z 1 ∧ HasLineDerivAt ℝ f (Y f z) z I) ∧
      Continuous (Dz f) ∧ ¬Continuous (X f) ∧ ¬Continuous (Y f) := by
  intro f
  have H (z : ℂ) : HasLineDerivAt ℝ f (X f z) z 1 ∧
      HasLineDerivAt ℝ f (Y f z) z I ∧ Y f z = -I * X f z := by
    obtain ⟨a,ha,hb⟩ := exercise_2_2_4.1 z
    have x : HasLineDerivAt ℝ f (conj a) z 1 :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ha
    have y : HasLineDerivAt ℝ f (conj (I*a)) z I :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hb
    simp only [X,Y,x.lineDeriv,y.lineDeriv]
    exact ⟨x,y,by simp⟩
  have E : Y f = fun z => -I * X f z := funext fun z => (H z).2.2
  have b : ¬Continuous (X f) := by
    intro x
    have y : Continuous (Y f) := by rw [E]; fun_prop
    have d := p028_l182 isOpen_univ (mem_univ 0) (fun z _ => (H z).1)
      (fun z _ => (H z).2.1) x.continuousOn y.continuousOn
    apply bad
    simpa [Function.comp_def,f] using (continuous_conj.continuousAt.comp d.continuousAt)
  refine ⟨fun z => ⟨(H z).1,(H z).2.1⟩,?_,b,?_⟩
  · have : Dz f = fun _ => 0 := by
      funext z; unfold Dz p032_l07; rw [show Y f z = -I * X f z from congrFun E z] <;> simp [Dz,p032_l07,← mul_assoc]
    rw [this]; exact continuous_const
  · intro y; apply b
    have e : X f = fun z => I * Y f z := by funext z; rw [show Y f z = -I * X f z from congrFun E z]; simp [← mul_assoc]
    rw [e]; fun_prop
abbrev ConjugatedSpike := p034_l119

theorem exercise_2_2_12_b :
    ∃ f : ℂ → ℂ, (∀ z, HasLineDerivAt ℝ f (X f z) z 1 ∧ HasLineDerivAt ℝ f (Y f z) z I) ∧
      Continuous (Dz f) ∧ ¬Continuous (X f) ∧ ¬Continuous (Y f) :=
  ⟨(conj : ℂ → ℂ) ∘ spike,p034_l119⟩
abbrev ContinuousDzDiscontinuousPartials := exercise_2_2_12_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
