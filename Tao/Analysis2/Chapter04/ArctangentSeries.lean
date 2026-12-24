import Tao.Analysis2.Chapter04.Arctangent
import Tao.Analysis2.Chapter03.LogarithmSeries

/-! Exercise 4.7.9 (PDF 105). Substitute the negative square in the
geometric series and integrate term by term as in Theorem 4.5.6(e). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter11

def oddCoefficient (n : ℕ) := (-1:ℝ)^n / (2*(n:ℝ)+1)

theorem arcPowerIntegral (n : ℕ) {a b : ℝ} (h : a ≤ b) :
    RI (Icc a b) (fun t => (-t^2)^n)
      (oddCoefficient n * (b^(2*n+1) - a^(2*n+1))) := by
  have ht := integratedPowerTerm 0 (fun _ => (-1)^n) (2*n) h
  have he : PowerTerm 0 (fun _ => (-1)^n) (2*n) = fun t => (-t^2)^n := by
    funext t
    rw [PowerTerm,definition_4_1_1,sub_zero,show -t^2 = -1*t^2 by ring,mul_pow,← pow_mul]
  rw [he,sub_zero,sub_zero] at ht
  push_cast at ht
  rw [oddCoefficient,div_mul_eq_mul_div]
  exact ht

theorem arcSeriesDifference {a b : ℝ} (ha : -1 < a) (h : a ≤ b) (hb : b < 1) :
    SumsTo (fun n => oddCoefficient n * (b^(2*n+1) - a^(2*n+1)))
      (arctangent b - arctangent a) := by
  have hh : max |a| |b| < 1 := max_lt (abs_lt.mpr ⟨ha,h.trans_lt hb⟩)
    (abs_lt.mpr ⟨ha.trans_le h,hb⟩)
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  have hp := (abs_nonneg a).trans_lt (max_lt_iff.mp hr).1
  have hm (x : ↥(Icc a b)) : -(x:ℝ)^2 ∈ centeredSegment r := by
    obtain ⟨l,u⟩ := max_lt_iff.mp hr
    have hv : |(x:ℝ)| < r := abs_lt.mpr
      ⟨(abs_lt.mp l).1.trans_le x.property.1,x.property.2.trans_lt (abs_lt.mp u).2⟩
    have hs : (x:ℝ)^2 < r := by nlinarith [sq_abs (x:ℝ),abs_nonneg (x:ℝ)]
    exact ⟨by linarith,by nlinarith [sq_nonneg (x:ℝ)]⟩
  have hu : UniformSeries (fun n (x : ↥(Icc a b)) => (-(x:ℝ)^2)^(n-1))
      (fun x => 1/(1+(x:ℝ)^2)) := by
    intro ε hε
    obtain ⟨N,hN,hb'⟩ := p068_l55 hp hr' ε hε
    refine ⟨N,hN,fun n hn x => ?_⟩
    have he := hb' n hn ⟨_,hm x⟩
    simpa only [powersFromZero,sub_neg_eq_add] using! he
  obtain ⟨L,hL,hs⟩ := integrateSeriesOnSet (F := fun n x => (-x^2)^(n-1))
    (s := fun n => oddCoefficient (n-1) * (b^(2*(n-1)+1) - a^(2*(n-1)+1)))
    (f := fun t => 1/(1+t^2)) (fun n _ => arcPowerIntegral (n-1) h) hu
  have hc : ContinuousOn (fun t : ℝ => 1/(1+t^2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) (by
      intro t _
      change 1 + t^2 ≠ 0
      positivity)
  have he := hL.unique (primitiveIntegral h hc (fun t _ => (exercise_4_7_8 t).2.2))
  rwa [he] at hs

theorem exercise_4_7_9_series {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    SumsTo (fun n => oddCoefficient n * x^(2*n+1)) (arctangent x) := by
  rcases le_total 0 x with h|h
  · have hs := arcSeriesDifference (by norm_num) h hx.2
    simpa [arctangentZero] using hs
  · have hs := proposition_7_2_14_b (arcSeriesDifference hx.1 h zero_lt_one) (-1)
    simpa [arctangentZero] using hs

abbrev ArctangentPowerSeries := @exercise_4_7_9_series

end

end Tao.Analysis2.Chapter04
