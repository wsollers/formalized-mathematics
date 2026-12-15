import Zorich.MathematicalAnalysis1.Chapter03.LimitProblems
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Real Filter Topology Set

def scaledStep (a x : ℝ) := x/(1+a*x)
def logResidual (a x : ℝ) :=
  (x+scaledStep 1 x)/2-log (1+x)-(scaledStep a x)^2/12+(scaledStep (a+1) x)^2/12
def residualSlope (a x : ℝ) :=
  x^2/(2*(1+x)^2) - x/(6*(1+a*x)^3) + x/(6*(1+(a+1)*x)^3)

lemma residualDerivative {a x : ℝ} (p : 0 ≤ a) (q : 0 ≤ x) :
    HasDerivAt (logResidual a) (residualSlope a x) x := by
  have t (b : ℝ) (r : 0 ≤ b) : HasDerivAt (scaledStep b) (1/(1+b*x)^2) x := by
    have u := (hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul b).const_add 1) (by positivity)
    convert! u using 1
    ring
  have h := ((((hasDerivAt_id' x).add (t 1 zero_le_one)).div_const 2).sub
    (((hasDerivAt_id' x).const_add 1).log (by positivity))).sub ((t a p).pow 2 |>.div_const 12)
  convert! h.add ((t (a+1) (by positivity)).pow 2 |>.div_const 12) using 1
  unfold residualSlope scaledStep
  norm_num; field_simp <;> ring

lemma residualMean {a x : ℝ} (p : 0 ≤ a) (q : 0 < x) :
    ∃ y > 0, logResidual a x = residualSlope a y*x := by
  obtain ⟨y,h,e⟩ := exists_hasDerivAt_eq_slope (logResidual a) (residualSlope a) q
    (fun z hz => (residualDerivative p hz.1).continuousAt.continuousWithinAt)
    (fun z hz => residualDerivative p hz.1.le)
  rw [show logResidual a 0 = 0 by simp [logResidual,scaledStep],sub_zero,sub_zero] at e
  exact ⟨y,h.1,((eq_div_iff q.ne').mp e).symm⟩

def correctedHarmonic (a : ℝ) (n : ℕ) :=
  (harmonic (n+1) : ℝ)-log (rank n)-1/rank n/2+(1/(rank n+a))^2/12

lemma correctedLimit (a : ℝ) :
    Tendsto (correctedHarmonic a) atTop (𝓝 eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have w := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right atTop a rankTop)
  change Tendsto (fun n => _) atTop _
  simpa [correctedHarmonic,Function.comp_def,rank] using
    (h.sub (example_3_1_1.1.div_const 2)).add ((w.pow 2).div_const 12)

lemma correctedIncrement {a : ℝ} (p : 0 ≤ a) (n : ℕ) :
    correctedHarmonic a (n+1)-correctedHarmonic a n = logResidual a (1/rank n) := by
  have k := rank_pos n
  have s (b : ℝ) (u : 0 ≤ b) : scaledStep b (1/rank n) = 1/(rank n+b) := by
    unfold scaledStep; field_simp <;> ring
  have j : log (1+1/rank n) = log (rank n+1)-log (rank n) := by
    rw [← Real.log_div (by positivity) k.ne',add_div,div_self k.ne']
  unfold correctedHarmonic logResidual
  rw [s _ zero_le_one,s a p,s (a+1) (by positivity),j,harmonic_succ (n+1),
    show rank (n+1) = rank n+1 by simp [rank,add_assoc],Rat.cast_add,Rat.cast_inv,
    Rat.cast_natCast,show ((n+1+1:ℕ):ℝ) = rank n+1 by simp [rank,add_assoc] <;> norm_num,
    show rank n+1+a = rank n+(a+1) by ring]
  ring

-- 167:42-42 claim EulerConstantDigits | Bound the two corrected harmonic sequences at rank 32 using rational bounds on log two.
theorem p167_l42 : 0.57721 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57722 := by
  have m : Monotone (correctedHarmonic 1) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨y,p,e⟩ := residualMean zero_le_one (one_div_pos.mpr (rank_pos n))
    have d : residualSlope 1 y = (12*y^3+47*y^4+60*y^5+24*y^6)/(6*(1+y)^3*(1+2*y)^3) := by
      norm_num [residualSlope]; field_simp <;> ring
    rw [← sub_nonneg,correctedIncrement zero_le_one,e,d]
    have := rank_pos n; positivity
  have l : Antitone (correctedHarmonic 0) := by
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨y,p,e⟩ := residualMean (le_refl (0:ℝ)) (one_div_pos.mpr (rank_pos n))
    have d : residualSlope 0 y = -(y^4/(6*(1+y)^3)) := by
      norm_num [residualSlope]; field_simp <;> ring
    rw [← sub_nonpos,correctedIncrement le_rfl,e,d]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (one_div_pos.mpr (rank_pos n)).le
  have v : log (rank 31) = 5 * log 2 := by
    rw [show rank 31 = (2:ℝ)^5 by norm_num [rank],Real.log_pow]; norm_num
  have h32 : harmonic (31+1) = 586061125622639 / 144403552893600 := by
    norm_num [harmonic,Finset.sum_range_succ]
  refine ⟨lt_of_lt_of_le ?_ (m.ge_of_tendsto (correctedLimit 1) 31),
    lt_of_le_of_lt (l.le_of_tendsto (correctedLimit 0) 31) ?_⟩
  all_goals
    rw [correctedHarmonic,v,h32]
    norm_num [rank]
    linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

abbrev EulerConstantDigits := @p167_l42

end
end Zorich.MathematicalAnalysis1.Chapter03
