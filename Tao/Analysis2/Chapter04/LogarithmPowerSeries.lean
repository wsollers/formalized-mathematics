import Tao.Analysis2.Chapter04.LogarithmLaws
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Theorem 4.5.6(e) and Exercise 4.5.5 (PDF 94–95). Integrate the
geometric series on a closed subinterval of (−1,1) using Theorem 4.1.6(e).
For negative x the interval runs from x to zero. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter11

variable {a b x : ℝ}

theorem exercise_4_5_5_integrate (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    SumsTo (fun n : ℕ => (b^(n+1)-a^(n+1))/((n:ℝ)+1))
      (-seriesLog (1-b) - -seriesLog (1-a)) := by
  have hs : Icc a b ⊆ centered 0 1 := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hp := example_4_2_2.1
  obtain ⟨L,hI,hL⟩ := theorem_4_1_6_e hab (fun _ hx => hp.inside (hs hx))
  have he : EqOn (PowerSeriesSum 0 (fun _ => 1)) reciprocal (Icc a b) :=
    fun t ht => sumOfConvergentTerms (hp.2.2.2 t (hs ht))
  have hn (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hb)
  have hc : ContinuousOn reciprocal (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => (hn t ht).ne')
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => -seriesLog (1-z)) (reciprocal t) t := by
    have ht' : HasDerivAt (fun z : ℝ => 1-z) (-1) t := (hasDerivAt_id' t).const_sub 1
    have h := ((theorem_4_5_6_a_derivative (hn t ht)).comp t ht').neg
    simpa only [Function.comp_def,Pi.neg_def,mul_neg_one,neg_neg,reciprocal] using h
  have primitive : Chapter03.RiemannArea (PowerSeriesSum 0 (fun _ => 1)) a b
      (-seriesLog (1-b) - -seriesLog (1-a)) :=
    areaByPrimitive (F := fun z => -seriesLog (1-z)) hab (hc.congr he)
      fun t ht => (hd t ht).congr_deriv (he ht).symm
  rw [hI.lower.unique primitive.lower] at hL
  change NumericalSeriesSumsTo _ _
  simpa only [sub_zero,one_mul,Nat.cast_add,Nat.cast_one] using hL

abbrev IntegratedGeometricDifference := @exercise_4_5_5_integrate

theorem theorem_4_5_6_e (hx : x ∈ Ioo (-1:ℝ) 1) :
    SumsTo (fun n : ℕ => x^(n+1)/((n:ℝ)+1)) (-seriesLog (1-x)) := by
  rcases le_total 0 x with h|h
  · have hs := exercise_4_5_5_integrate (by norm_num) h hx.2
    simpa [theorem_4_5_6_c.1] using hs
  · have hs := proposition_7_2_14_b (exercise_4_5_5_integrate hx.1 h zero_lt_one) (-1)
    simpa [theorem_4_5_6_c.1,neg_div] using hs

abbrev LogarithmByGeometricIntegration := @theorem_4_5_6_e

def logCoefficients (n : ℕ) : ℝ := (-1:ℝ)^(n+1) / n

theorem logZeroPrefix (a x : ℝ) : Prefix (terms a logCoefficients x) 1 = 0 := by
  simp [Prefix,definition_7_2_2_prefix,terms,PowerTerm,definition_4_1_1,logCoefficients]

theorem theorem_4_5_6_e_series (hx : x ∈ Ioo (0:ℝ) 2) :
    SumsTo (terms 1 logCoefficients x) (seriesLog x) := by
  have hm : 1-x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hs := proposition_7_2_14_b (theorem_4_5_6_e hm) (-1)
  rw [sub_sub_cancel,neg_mul,one_mul,neg_neg] at hs
  rw [DropPrefixLimit _ 1 _,logZeroPrefix,sub_zero]
  have he : (fun i => terms 1 logCoefficients x (1+i)) =
      fun i : ℕ => -1 * ((1-x)^(i+1)/((i:ℝ)+1)) := by
    funext i
    rw [terms,PowerTerm,definition_4_1_1,logCoefficients,Nat.add_comm 1 i,
      Nat.cast_add,Nat.cast_one,show 1-x = -1*(x-1) by ring,mul_pow,pow_succ _ (i+1)]
    ring
  rwa [he]

abbrev LogarithmExpansionAtOne := @theorem_4_5_6_e_series

theorem theorem_4_5_6_e_radius :
    Expansion (Ioi 0) seriesLog 1 1 logCoefficients ∧ Radius logCoefficients = 1 := by
  have he : centered 1 1 = Ioo (0:ℝ) 2 := by norm_num [centered]
  have hp : Expansion (Ioi 0) seriesLog 1 1 logCoefficients :=
    expansionOfSums zero_lt_one (by rw [he]; exact Ioo_subset_Ioi_self)
      (fun _ hx => theorem_4_5_6_e_series (he ▸ hx))
  refine ⟨hp,le_antisymm ?_ (by simpa using hp.2.2.1)⟩
  by_contra! h
  have ha := theorem_4_1_6_b (a := 1) (x := 2) (c := logCoefficients) (by norm_num; exact h)
  have ht := (drop_iff _ 1).mpr ha
  have heq : dropTerms 1 (fun n => |terms 1 logCoefficients 2 n|) = unitFrac := by
    funext i
    norm_num [dropTerms,terms,PowerTerm,definition_4_1_1,logCoefficients,unitFrac,
      Nat.add_comm 1 i,abs_mul,abs_div,abs_pow,abs_of_pos (show 0 < (i:ℝ)+1 by positivity)]
  rw [heq] at ht
  exact p190_l41.1 ht

abbrev LogarithmAnalyticAtOneRadius := theorem_4_5_6_e_radius

abbrev exercise_4_5_5 :=
  And.intro (@theorem_4_5_6_a_derivative) (And.intro (@theorem_4_5_6_a)
    (And.intro (@theorem_4_5_6_b) (And.intro theorem_4_5_6_c
      (And.intro (@theorem_4_5_6_d) (And.intro (@theorem_4_5_6_e) theorem_4_5_6_e_radius)))))

abbrev VerifyLogarithmProperties := exercise_4_5_5

end

end Tao.Analysis2.Chapter04
