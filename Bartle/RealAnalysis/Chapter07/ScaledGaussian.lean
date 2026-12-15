import Bartle.RealAnalysis.Chapter07.CircularDecimals

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real Finset

abbrev coeff (k : ℕ) := 4*(-1:ℝ)^k/k.factorial
abbrev approxBell := series coeff (fun k => 2*k) 12
abbrev scaledBell (x : ℝ) := 4*bell x

theorem bellResidual (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) :
    |scaledBell x-approxBell x| ≤ 0.00000001 := by
  let D : Jet := fun k y => (-1:ℝ)^k*exp (-y)
  have A : SmoothSegment D 11 0 1 := by
    refine ⟨fun k _ => by unfold D; fun_prop,fun k _ y _ => ?_⟩
    convert ((hasDerivAt_id' y).neg.exp.const_mul ((-1:ℝ)^k)) using 1 <;> try rfl
    unfold D; simp only [pow_succ,Pi.neg_apply]; ring
  have b : approxBell x = 4*p196_l21 D 11 0 (x^2) := by
    unfold approxBell series p196_l21
    rw [mul_sum]; apply sum_congr rfl
    intro k _
    simp [D,coeff,pow_mul]; ring
  rw [b]
  have U := pow_le_one₀ i.1 i.2 (n := 2)
  rcases (sq_nonneg x).eq_or_lt with e|p
  · norm_num [scaledBell,bell,← e,evalCenter,D]
  obtain ⟨c,j,h⟩ := theorem_6_4_1_corrected A (by norm_num) ⟨p.le,U⟩ p.ne
  rw [uIoo_of_lt p] at j
  have B := mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr j.1.le))
    (by positivity : 0 ≤ (x^2)^12) (pow_le_one₀ p.le U)
  change |4*bell x-4*p196_l21 D 11 0 (x^2)| ≤ _
  norm_num [D,Nat.factorial] at h
  unfold bell; rw [abs_le]; constructor <;> linarith [show 0 ≤ exp (-c)*(x^2)^12 by positivity]

theorem perturbation (m : ℕ) (p : 0 < m) :
    |simpson scaledBell 0 1 (2*m)-simpson approxBell 0 1 (2*m)| ≤ 0.00000001 := by
  rw [simpson,simpson,Nat.mul_div_cancel_left _ (by decide : 0 < 2),combine,combine,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range m, pitch 0 1 m*0.00000001 := by
      apply sum_le_sum
      intro i j
      obtain ⟨l,h,r⟩ := grid zero_lt_one p (mem_range.mp j)
      let u := node 0 1 m i
      let v := node 0 1 m (i+1)
      have B := abs_le.mp (bellResidual u ⟨l,h.le.trans r⟩)
      have C := abs_le.mp (bellResidual ((u+v)/2) ⟨by unfold u v; linarith,by unfold u v; linarith⟩)
      have E := abs_le.mp (bellResidual v ⟨l.trans h.le,r⟩)
      have P : 0 ≤ v-u := sub_nonneg.mpr h.le
      rw [← nodeWidth 0 1 m i,spanel,spanel,← sub_div,← mul_sub,abs_div,abs_mul,
        abs_of_nonneg P,abs_of_pos (by norm_num : (0:ℝ) < 6),mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ P
      rw [div_le_iff₀ (by norm_num),abs_le]
      unfold u v at *; constructor <;> linarith [B.1,B.2,C.1,C.2,E.1,E.2]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; unfold pitch; field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p236_l55 :
    |simpson scaledBell 0 1 8-J scaledBell 0 1| ≤ 1/36864 ∧
    |simpson scaledBell 0 1 16-J scaledBell 0 1| ≤ 1/589824 := by
  let K := result coeff (fun k => 2*k) 12
  have H := (value zero_lt_one (theorem_7_2_6 zero_lt_one
    (show ContinuousOn scaledBell (Icc 0 1) by unfold scaledBell bell; fun_prop))).sub
    (seriesValue coeff (fun k => 2*k) 12)
  have U := theorem_7_1_4_c zero_lt_one H (example_7_1_3_a 0.00000001 0 1)
    fun x i => (abs_le.mp (bellResidual x i)).2
  have V := theorem_7_1_4_c zero_lt_one (example_7_1_3_a (-0.00000001) 0 1) H
    fun x i => (abs_le.mp (bellResidual x i)).1
  have T : |simpson approxBell 0 1 8-K| < 0.000008 ∧ |simpson approxBell 0 1 16-K| < 0.0000005 := by
    norm_num [K,result,approxBell,series,simpson,spanel,node,pitch,combine,sum_range_succ,coeff,Nat.factorial]
  have X := abs_le.mp (perturbation 4 (by decide))
  have Y := abs_le.mp (perturbation 8 (by decide))
  norm_num only [show 2*4 = (8:ℕ) by decide,show 2*8 = (16:ℕ) by decide] at X Y
  unfold K at T
  rw [abs_lt,abs_lt] at T
  rw [abs_le,abs_le]; split_ands <;> linarith [T.1.1,T.1.2,T.2.1,T.2.2,X.1,X.2,Y.1,Y.2]

abbrev ScaledGaussianEstimates := @p236_l55

end
end Bartle.RealAnalysis.Chapter07
