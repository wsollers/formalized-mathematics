import Trench.IntroductionToRealAnalysis.Chapter03.TwoTails

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology

private theorem exp_change {f : ℝ → ℝ} (C : ContinuousOn f (Ici 1)) :
    Conv f 1 atTop ↔ Conv (fun t => f (exp t)*exp t) 0 atTop := by
  have I : LocalOn f (Ici (exp 0)) := by rw [exp_zero]; exact local_cont ordConnected_Ici C
  have T := ray_change I (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt)
    (local_cont ordConnected_Ici continuous_exp.continuousOn)
    (fun _ _ _ _ e => exp_le_exp.mpr e) tendsto_exp_atTop
  have H : LocalOn (fun t => f (exp t)*exp t) (Ici 0) :=
    local_cont ordConnected_Ici ((C.comp continuous_exp.continuousOn (fun x hx =>
      one_le_exp_iff.mpr hx)).mul continuous_exp.continuousOn)
  simp only [exp_zero,abs_of_pos (exp_pos _),p174_l39 (infEnd 0),H,true_and] at T
  exact T.symm

private theorem growing_cosine {s : ℝ} (h : 0 ≤ s) :
    ¬ Conv (fun t => exp (s*t)*cos t) 0 atTop := by
  refine exercise_3_4_30 (infEnd 0) (by fun_prop)
    (local_cont ordConnected_Ici continuous_cos.continuousOn) zero_lt_one
    (fun _ ht => one_le_exp_iff.mpr (mul_nonneg h ht)) zero_lt_one ?_
  intro c hc
  obtain ⟨n,hn⟩ := ((Chapter02.phase 0).eventually (eventually_gt_atTop c)).exists
  let a := (n:ℝ)*(2*π)
  have k : c < a := by simpa [a] using hn
  have l := lt_add_of_pos_right a (half_pos pi_pos)
  have P (x : ℝ) (hx : x ∈ Icc a (a+π/2)) : 0 ≤ cos x := by
    rw [show x = (x-a)+n*(2*π) by unfold a; ring,cos_add_nat_mul_two_pi]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],by linarith [hx.2]⟩
  refine ⟨a,(show 0 ≤ c from hc).trans k.le,_,(show 0 ≤ c from hc).trans (k.trans l).le,k,l,
    .inl P,?_⟩
  rw [(p188_l43 (lemma_5_2_7 l.le continuous_cos.continuousOn) (g := fun t => |cos t|)
    (fun t ht => (abs_of_nonneg (P t ht)).symm)).2,
    primitive l.le continuous_cos.continuousOn (F := sin) (fun t _ => hasDerivAt_sin t)]
  have U : sin a = 0 := by simpa [a] using sin_add_nat_mul_two_pi 0 n
  rw [U,add_comm (a : ℝ),show a = n*(2*π) from rfl,sin_add_nat_mul_two_pi,sin_pi_div_two,sub_zero]

theorem exercise_3_4_25_c (p : ℝ) :
    let f := fun x : ℝ => x^p*cos (log x)
    (Absolute f 1 (Ici 1) atTop ↔ p < -1) ∧ ¬ Conditional f 1 (Ici 1) atTop := by
  intro f
  have C : ContinuousOn f (Ici 1) := by
    intro x hx
    have e := zero_lt_one.trans_le (mem_Ici.mp hx)
    exact (continuousWithinAt_id.rpow_const (.inl e.ne')).mul (continuous_cos.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.log e.ne'))
  have H := local_cont ordConnected_Ici C
  have E : (fun t => f (exp t)*exp t) = fun t => exp ((p+1)*t)*cos t := by
    ext t
    unfold f; rw [log_exp,← exp_mul,show (p+1)*t = t*p+t by ring,exp_add]; ring
  have B (h : Conv f 1 atTop) : p < -1 := by
    by_contra! k
    have z := (exp_change C).mp h
    rw [E] at z
    exact growing_cosine (by linarith : 0 ≤ p+1) z
  have A (h : p < -1) : Absolute f 1 (Ici 1) atTop := by
    refine ⟨H,compare_late (infEnd 1) (local_abs H) (example_3_4_3 (-p)).1 ?_
      ((conv_power _).mpr (by linarith))⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold f
    rw [abs_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hx p),kernel,rpow_neg hx.le,one_div,inv_inv]
    exact mul_le_of_le_one_right (rpow_pos_of_pos hx p).le (abs_cos_le_one _)
  exact ⟨⟨fun h => B (theorem_3_4_9 (infEnd 1) h),A⟩,fun k => k.2.2 (A (B k.2.1)).2⟩
abbrev LogCosineCannotConvergeConditionally := exercise_3_4_25_c -- 179:27-30

end Trench.IntroductionToRealAnalysis.Chapter03
