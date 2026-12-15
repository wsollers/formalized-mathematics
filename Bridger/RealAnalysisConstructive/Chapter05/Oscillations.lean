import Bridger.RealAnalysisConstructive.Chapter05.Limits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04

theorem exercise_5_3_16_parts {M : ℝ} (o : 1 ≤ M) :
    area sineRatio 1 M = -cos M/M-(-cos 1/1)-area cosSq 1 M := by
  have n : ∀ x ∈ Icc (1:ℝ) M, x ≠ 0 := fun _ i => (zero_lt_one.trans_le i.1).ne'
  have u : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc 1 M) := by
    rw [uIcc_of_le o]; exact continuousOn_id.inv₀ n
  have v : ContinuousOn (fun x : ℝ => -(x^2)⁻¹) (Icc 1 M) :=
    ((continuousOn_id.pow 2).inv₀ (fun x j => pow_ne_zero _ (n x j))).neg
  have t := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt u
    continuous_cos.neg.continuousOn (u' := fun x => -(x^2)⁻¹) (v' := sin)
    (fun x j => hasDerivAt_inv (by
      rw [min_eq_left o,max_eq_right o] at j; exact n x (Ioo_subset_Icc_self j)))
    (fun x _ => by simpa using (hasDerivAt_cos x).neg) (v.intervalIntegrable_of_Icc o)
    (continuous_sin.intervalIntegrable _ _)
  rw [areaEq o (ucCont (p200_l56 (by simp))),areaEq o
    (ucCont (cosLocal (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans_le o))))]
  simpa only [sineRatio,cosSq,Pi.neg_apply,div_eq_mul_inv,neg_mul_neg,mul_comm] using t
abbrev SineRatioByParts := @exercise_5_3_16_parts

theorem exercise_5_3_16_a : AtRight sineRatio 1 := by
  obtain ⟨L,t⟩ := exercise_5_3_10_corrected
  have h : Tendsto (fun x => -cos x/x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg (-cos x/x))) ?_
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    filter_upwards [eventually_gt_atTop 0] with x p
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos p,← one_div]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) p.le
  refine ⟨_,((h.sub_const (-cos 1/1)).sub t).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M o
  exact (exercise_5_3_16_parts o).symm
abbrev SineRatioConverges := @exercise_5_3_16_a

def waveMass (x : ℝ) := |sinc x|
def p201_l40 (n : ℕ) := area waveMass (n*π) ((n+1:ℝ)*π)
abbrev Arch := p201_l40

lemma waveCont : Continuous waveMass := continuous_sinc.abs

lemma archShift (n : ℕ) (x : ℝ) (p : 0 ≤ x) (q : x ≤ π) : |sin (x+n*π)| = sin x := by
  rw [sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi p q)]

theorem exercise_5_3_16_hint (n : ℕ) (x : ℝ) (i : x ∈ Icc (π/6) (5*π/6)) :
    1/2 ≤ |sin (x+n*π)| := by
  rw [archShift n x (by linarith [i.1,pi_pos]) (by linarith [i.2,pi_pos]),← sin_pi_div_six]
  rcases le_total x (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h i.1
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith [i.2])
abbrev BroadSineArch := @exercise_5_3_16_hint

lemma pairedMass (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 < x+y)
    (s : |sin x| = |sin y|) : 4/(x+y)*|sin x| ≤ waveMass x+waveMass y := by
  rcases p.eq_or_lt with i|i
  · rw [← i,sin_zero,abs_zero,mul_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases q.eq_or_lt with j|j
  · rw [s,← j,sin_zero,abs_zero,mul_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [waveMass,waveMass,sinc_of_ne_zero i.ne',sinc_of_ne_zero j.ne',abs_div,abs_div,
    abs_of_pos i,abs_of_pos j,← s]
  have h : 4/(x+y) ≤ 1/x+1/y := by field_simp; nlinarith [sq_nonneg (x-y)]
  calc
    _ ≤ (1/x+1/y)*|sin x| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by ring

theorem exercise_5_3_16_arch (n : ℕ) : 1/(2*(n:ℝ)+1) < Arch n := by
  let a : ℝ := n*π
  let b : ℝ := (n+1:ℝ)*π
  have p : 0 ≤ a := by unfold a; positivity
  have e : b = a+π := by unfold b a; ring
  have o : a ≤ b := by linarith [pi_pos]
  have r : 0 < a+b := by linarith [pi_pos]
  have m : area (fun x => |sin x|) a b = 2 := by
    rw [areaEq o continuous_sin.abs.continuousOn]
    have h : EqOn (fun x => |sin x|) (fun x => sin (x-a)) (uIcc a b) := by
      rw [uIcc_of_le o]
      intro x i
      simpa only [← show a = n*π from rfl, sub_add_cancel] using
        archShift n (x-a) (by linarith [i.1]) (by linarith [i.2])
    rw [intervalIntegral.integral_congr h,intervalIntegral.integral_comp_sub_right,
      integral_sin,sub_self,show b-a = π by linarith,cos_zero,cos_pi]
    norm_num
  let g := fun x => waveMass (a+b-x)
  have v : Continuous g := waveCont.comp (by fun_prop : Continuous (fun x => a+b-x))
  have w : area g a b = area waveMass a b := by
    rw [areaEq o v.continuousOn,areaEq o waveCont.continuousOn]
    simpa [g] using intervalIntegral.integral_comp_sub_left waveMass (a+b) (a := a) (b := b)
  have h := areaMono o (f := fun x => 4/(a+b)*|sin x|) (g := lin 1 1 waveMass g)
    (continuousOn_const.mul continuous_sin.abs.continuousOn)
    (ucCont (p192_l16 (contUC waveCont.continuousOn) (contUC v.continuousOn) _ _))
    (fun x i => by
      have t := archShift n (x-a) (by linarith [i.1]) (by linarith [i.2])
      have z := archShift n (π-(x-a)) (by linarith [i.2]) (by linarith [i.1])
      rw [← show a = n*π from rfl,sub_add_cancel] at t
      rw [← show a = n*π from rfl,show π-(x-a)+a = a+b-x by linarith,sin_pi_sub] at z
      have l := pairedMass x (a+b-x) (p.trans i.1) (by linarith [i.2])
        (by linarith) (t.trans z.symm)
      simpa only [lin,one_mul,g,show x+(a+b-x) = a+b by ring] using l)
  rw [areaScale o continuous_sin.abs.continuousOn,m,
    proposition_5_2_10 o waveCont.continuousOn v.continuousOn,w] at h
  simp only [one_mul] at h
  have k : 1/(2*(n:ℝ)+1) < 4/(a+b) := by
    rw [div_lt_div_iff₀ (by positivity) r]
    dsimp [a,b]
    nlinarith [mul_lt_mul_of_pos_left pi_lt_four (show 0 < 2*(n:ℝ)+1 by positivity)]
  change 1/(2*(n:ℝ)+1) < area waveMass a b
  linarith
abbrev StrictArchLowerBound := @exercise_5_3_16_arch

lemma massPrefix (n : ℕ) : pref harm n ≤ 2*area waveMass 0 (n*π) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have j : (n:ℝ)*π ∈ Icc 0 ((n+1:ℝ)*π) :=
      ⟨by positivity,by linarith [pi_pos]⟩
    have k : harm n ≤ 2*(1/(2*(n:ℝ)+1)) := by
      unfold harm; field_simp; linarith
    have m := exercise_5_3_16_arch n
    unfold Arch p201_l40 at m
    rw [pref,Finset.sum_range_succ,Nat.cast_succ,← p186_l103 j (contUC waveCont.continuousOn)]
    unfold pref at ih; linarith

theorem exercise_5_3_16_b : Tendsto (area (fun x => |sineRatio x|) 1) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨n,t⟩ := (proposition_3_3_16.eventually
    (eventually_ge_atTop (2*(C+area waveMass 0 1)))).exists
  filter_upwards [eventually_ge_atTop (n*π),eventually_ge_atTop 1] with x j i
  have m := localOfCont ordConnected_univ waveCont.continuousOn
  have z := localNonneg m (mem_univ _) (mem_univ _) j (fun _ _ => abs_nonneg _)
  rw [← areaCongr i waveCont.continuousOn (g := fun x => |sineRatio x|)
    (fun _ h => congrArg abs (sinc_of_ne_zero (zero_lt_one.trans_le h.1).ne'))]
  linarith [massPrefix n,localCut ordConnected_univ m (mem_univ 0) (mem_univ x) (mem_univ (n*π)),
    localCut ordConnected_univ m (mem_univ 0) (mem_univ x) (mem_univ 1)]
abbrev AbsoluteSineRatioEscapes := @exercise_5_3_16_b

theorem exercise_5_3_16 : AtRight sineRatio 1 ∧ ¬ AtRight (fun x => |sineRatio x|) 1 :=
  ⟨exercise_5_3_16_a,fun ⟨_,t⟩ => not_tendsto_atTop_of_tendsto_nhds t exercise_5_3_16_b⟩
abbrev ConditionalSineIntegral := @exercise_5_3_16

end
end Bridger.RealAnalysisConstructive.Chapter05
