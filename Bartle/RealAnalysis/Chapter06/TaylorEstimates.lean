import Bartle.RealAnalysis.Chapter06.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Real Set Finset Filter Topology
variable {x a : ℝ} {n : ℕ}

abbrev binomialJet (p : ℝ) : Jet
  | 0 => fun x => (1+x)^p
  | 1 => fun x => p*(1+x)^(p-1)
  | 2 => fun x => p*(p-1)*(1+x)^(p-2)
  | _ => fun x => p*(p-1)*(p-2)*(1+x)^(p-3)

theorem fractionalExpansion (p : ℝ) (h : -1 < x) (z : x ≠ 0) :
    ∃ c ∈ uIoo 0 x, (1+x)^p = 1+p*x+p*(p-1)/2*x^2 +
      p*(p-1)*(p-2)/6*(1+c)^(p-3)*x^3 := by
  have H : ∀ k ≤ 2, ∀ t ∈ Set.Ioi (-1:ℝ),
      HasDerivAt (binomialJet p k) (binomialJet p (k+1) t) t := by
    intro k hk t ht
    have q : 0 < 1+t := by linarith [show -1 < t from ht]
    have E (r : ℝ) : HasDerivAt (fun y => (1+y)^r) (r*(1+t)^(r-1)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).rpow_const (p := r) (.inl q.ne')
    interval_cases k
    · exact E p
    · simpa [binomialJet,show p-1-1 = p-2 by ring,mul_assoc] using (E (p-1)).const_mul p
    simpa [binomialJet,show p-2-1 = p-3 by ring,mul_assoc] using (E (p-2)).const_mul (p*(p-1))
  obtain ⟨c,m,e⟩ := localTaylor ordConnected_Ioi (show (0:ℝ) ∈ Set.Ioi (-1) by norm_num) h H z.symm
  norm_num [p196_l30,p196_l21,sum_range_succ,binomialJet,Nat.factorial] at e
  exact ⟨c,m,by linarith⟩

theorem example_6_4_2_a (h : -1 < x) :
    ∃ c ∈ uIcc 0 x, (x ≠ 0 → c ∈ uIoo 0 x) ∧
      (1+x)^((1:ℝ)/3) = 1+x/3-x^2/9+5/81*(1+c)^((-8:ℝ)/3)*x^3 := by
  by_cases q : x = 0
  · subst x; exact ⟨0,by simp,by simp,by simp⟩
  obtain ⟨c,m,e⟩ := fractionalExpansion (1/3) h q
  rw [show (1:ℝ)/3-3 = -8/3 by norm_num] at e
  exact ⟨c,Ioo_subset_Icc_self m,fun _ => m,by linarith⟩

theorem exercise_6_4_7 (h : 0 < x) :
    |(1+x)^((1:ℝ)/3)-(1+x/3-x^2/9)| ≤ 5/81*x^3 := by
  obtain ⟨c,_,q,e⟩ := example_6_4_2_a (by linarith : -1 < x)
  have m := q h.ne'
  rw [uIoo_of_lt h] at m
  have p := m.1
  rw [e,add_sub_cancel_left,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)).le) (by positivity)

theorem p197_l50 : |(1.3:ℝ)^((1:ℝ)/3)-1.09| ≤ 1/600 ∧ (1:ℝ)/600 < 0.005 := by
  have t := exercise_6_4_7 (by norm_num : (0:ℝ) < 0.3)
  norm_num at t ⊢; exact t

theorem exercise_6_4_7_values :
    |(1.2:ℝ)^((1:ℝ)/3)-239/225| ≤ 1/2025 ∧ |(2:ℝ)^((1:ℝ)/3)-11/9| ≤ 5/81 := by
  have u := exercise_6_4_7 (by norm_num : (0:ℝ) < 0.2)
  have v := exercise_6_4_7 (by norm_num : (0:ℝ) < 1)
  norm_num at u v ⊢; exact ⟨u,v⟩

theorem hint_6_4_4 (h : 0 < x) :
    0 < √(1+x)-(1+x/2-x^2/8) ∧ √(1+x)-(1+x/2-x^2/8) < x^3/16 ∧
    √(1+x)-(1+x/2) < 0 := by
  obtain ⟨c,m,e⟩ := fractionalExpansion (1/2) (by linarith : -1 < x) h.ne'
  rw [uIoo_of_lt h] at m
  rw [← sqrt_eq_rpow] at e
  have p := m.1
  have L := rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < 1+c) (by norm_num : (1:ℝ)/2-3 < 0)
  have B := mul_lt_mul_of_pos_right L (pow_pos h 3)
  have A : 0 < (1+c)^((1:ℝ)/2-3)*x^3 := by positivity
  exact ⟨by linarith,by linarith,by nlinarith [sq_sqrt (by linarith : 0 ≤ 1+x),sqrt_nonneg (1+x)]⟩

theorem exercise_6_4_4 (h : 0 < x) : 1+x/2-x^2/8 ≤ √(1+x) ∧ √(1+x) ≤ 1+x/2 :=
  ⟨(sub_pos.mp (hint_6_4_4 h).1).le,(sub_neg.mp (hint_6_4_4 h).2.2).le⟩

theorem hint_6_4_5 : √(1.2:ℝ) ∈ Set.Ioo 1.095 1.1 ∧ √(2:ℝ) ∈ Set.Ioo 1.375 1.5 := by
  obtain ⟨u,_,v⟩ := hint_6_4_4 (by norm_num : (0:ℝ) < 0.2)
  obtain ⟨w,_,z⟩ := hint_6_4_4 (by norm_num : (0:ℝ) < 1)
  norm_num at u v w z ⊢; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem exercise_6_4_5 :
    |√1.2-1.0975| < 0.0025 ∧ |√2-1.4375| < 0.0625 ∧
    ∀ l r c d : ℝ, |l-c| ≤ d → |r-c| ≤ d → (r-l)/2 ≤ d := by
  obtain ⟨⟨u,v⟩,w,z⟩ := hint_6_4_5
  refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  exact fun l r c d p q => by linarith [(abs_le.mp p).1,(abs_le.mp q).2]

theorem exercise_6_4_6 :
    0 < √1.2-1.095 ∧ √1.2-1.095 < 0.0005 ∧ 0 < √2-1.375 ∧ √2-1.375 < 0.0625 ∧
    |√1.2-1.09525| < 0.00025 ∧ |√2-1.40625| < 0.03125 := by
  obtain ⟨u,v,_⟩ := hint_6_4_4 (by norm_num : (0:ℝ) < 0.2)
  obtain ⟨w,z,_⟩ := hint_6_4_4 (by norm_num : (0:ℝ) < 1)
  norm_num at u v w z ⊢
  simp only [abs_lt]; split_ands <;> linarith

abbrev logJet : Jet
  | 0 => fun t => log (1+t)
  | k+1 => fun t => (-1:ℝ)^k*k.factorial/(1+t)^(k+1)

theorem logChain (k : ℕ) (t : ℝ) (h : -1 < t) :
    HasDerivAt (logJet k) (logJet (k+1) t) t := by
  have p : 0 < 1+t := by linarith
  cases k with
  | zero => simpa [logJet] using ((hasDerivAt_id' t).const_add 1).log p.ne'
  | succ k =>
    convert (hasDerivAt_const t ((-1:ℝ)^k*k.factorial)).div
      (((hasDerivAt_id' t).const_add 1).pow (k+1)) (show (1+t)^(k+1) ≠ 0 from pow_ne_zero _ p.ne') using 1
    all_goals first | rfl | (simp [logJet,Pi.pow_apply,Nat.factorial_succ,pow_succ]; field_simp [p.ne'] <;> ring)

theorem p198_l46 (n : ℕ) (x : ℝ) : p196_l21 logJet n 0 x =
    ∑ k ∈ range n, (-1:ℝ)^k*x^(k+1)/((k:ℝ)+1) := by
  rw [p196_l21,sum_range_succ']
  simp [logJet,Nat.factorial_succ]
  apply sum_congr rfl
  intro k _
  field_simp

theorem p198_l53_corrected (n : ℕ) (h : 0 < x) : ∃ c ∈ Set.Ioo 0 x,
    log (1+x)-p196_l21 logJet n 0 x = (-1:ℝ)^n*x^(n+1)/((n:ℝ)+1)/(1+c)^(n+1) := by
  obtain ⟨c,m,e⟩ := localTaylor (D := logJet) (n := n) ordConnected_Ioi
    (show (0:ℝ) ∈ Set.Ioi (-1) by norm_num) (show x ∈ Set.Ioi (-1) from by change -1 < x; linarith)
    (fun k _ t ht => logChain k t ht) h.ne
  rw [uIoo_of_lt h] at m
  refine ⟨c,m,?_⟩
  rw [show log (1+x)-p196_l21 logJet n 0 x = _ from e]
  have q := m.1
  simp [logJet,Nat.factorial_succ]; field_simp

theorem p198_l53_counterexample :
    ¬ ∃ c ∈ Set.Ioo (0:ℝ) (1/4), log (1+1/4)-p196_l21 logJet 1 0 (1/4) = -c^2/2*(1/4)^2 := by
  obtain ⟨d,⟨u,v⟩,e⟩ := p198_l53_corrected 1 (by norm_num : (0:ℝ) < 1/4)
  rintro ⟨c,⟨p,q⟩,w⟩
  rw [w] at e
  norm_num at e
  field_simp at e
  have H : c*(1+d) < 1 := by nlinarith
  nlinarith [sq_lt_sq' (show -(1:ℝ) < c*(1+d) by nlinarith) H]

theorem example_6_4_3_b (k : ℕ) (p : 0 < x) :
    p196_l21 logJet (2*k) 0 x < log (1+x) ∧ log (1+x) < p196_l21 logJet (2*k+1) 0 x := by
  obtain ⟨c,⟨u,_⟩,e⟩ := p198_l53_corrected (2*k) p
  obtain ⟨d,⟨v,_⟩,w⟩ := p198_l53_corrected (2*k+1) p
  rw [pow_mul,neg_one_sq,one_pow] at e
  rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul,neg_div,neg_div] at w
  exact ⟨sub_pos.mp (by rw [e]; positivity),sub_neg.mp (by rw [w]; exact neg_neg_of_pos (by positivity))⟩

theorem exercise_6_4_11_counterexample :
    ¬ |log (1+0)-p196_l21 logJet 1 0 0| < (0:ℝ)^2/2 := by simp [evalCenter,logJet]

theorem exercise_6_4_11_corrected (n : ℕ) (h : 0 < x) :
    |log (1+x)-p196_l21 logJet n 0 x| < x^(n+1)/((n:ℝ)+1) := by
  obtain ⟨c,⟨p,_⟩,e⟩ := p198_l53_corrected n h
  rw [e,abs_div,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by positivity),abs_of_pos (by positivity),abs_of_pos (by positivity)]
  exact div_lt_self (by positivity) (one_lt_pow₀ (by linarith) (by omega))

theorem hint_6_4_11 :
    |log 1.5-p196_l21 logJet 4 0 0.5| < 0.01 ∧ |log 1.5-p196_l21 logJet 7 0 0.5| < 0.001 ∧
    |log 1.5-0.40| < 0.01 ∧ |log 1.5-0.405| < 0.001 := by
  have U := exercise_6_4_11_corrected 4 (by norm_num : (0:ℝ) < 0.5)
  have V := exercise_6_4_11_corrected 7 (by norm_num : (0:ℝ) < 0.5)
  rw [show (1:ℝ)+0.5 = 1.5 by norm_num] at U V
  refine ⟨U.trans (by norm_num),V.trans (by norm_num),?_⟩
  have A := example_6_4_3_b 2 (by norm_num : (0:ℝ) < 0.5)
  have B := example_6_4_3_b 3 (by norm_num : (0:ℝ) < 0.5)
  norm_num [p198_l46,sum_range_succ] at A B
  simp only [abs_lt]; norm_num; split_ands <;> linarith [A.1,A.2,B.1,B.2]

abbrev CubeRootTaylor := @example_6_4_2_a
abbrev CubeRootBound := @exercise_6_4_7
abbrev CubeRootDecimal := @p197_l50
abbrev TwoCubeRoots := @exercise_6_4_7_values
abbrev SquareRootRemainders := @hint_6_4_4
abbrev SquareRootEnclosure := @exercise_6_4_4
abbrev SquareRootIntervals := @hint_6_4_5
abbrev BestIntervalRadius := @exercise_6_4_5
abbrev ImprovedSquareRoots := @exercise_6_4_6
abbrev AlternatingLogPolynomial := @p198_l46
abbrev LogRemainderCorrected := @p198_l53_corrected
abbrev LogRemainderObstruction := @p198_l53_counterexample
abbrev LogBracketing := @example_6_4_3_b
abbrev LogStrictEndpoint := @exercise_6_4_11_counterexample
abbrev StrictLogError := @exercise_6_4_11_corrected
abbrev LogOneHalfDecimal := @hint_6_4_11

end
end Bartle.RealAnalysis.Chapter06
