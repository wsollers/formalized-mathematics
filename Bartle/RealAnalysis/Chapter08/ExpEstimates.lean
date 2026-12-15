import Bartle.RealAnalysis.Chapter08.Logarithm
import Bartle.RealAnalysis.Chapter03.Approximations

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Real Chapter03 Chapter06 Chapter07
open Finset (range sum_range_succ)
variable {x a : ℝ} {n : ℕ}

theorem exercise_8_3_1 (p : 0 < x) (q : 2*x < n) :
    |exp x-ExpSection n x| < 2*mon (n+1) x := by
  have v := (p252_l47 p).2.2 x (mem_univ _)
  have t (m : ℕ) (l : n < m) := p252_l40 p (show |x| ≤ x by rw [abs_of_pos p]) q l
  have u := (t _ (Nat.lt_succ_self n)).2.2
  rw [mul_comm]
  refine lt_of_le_of_lt (le_of_tendsto (v.sub_const (ExpSection n x)).abs ?_)
    (mul_lt_mul_of_pos_left u (by unfold mon; positivity))
  exact (eventually_gt_atTop n).mono fun m h => (t m h).1.trans (t m h).2.1.le
abbrev StrictExpTruncation := @exercise_8_3_1

theorem hint_8_3_1 : |EulerBase - 8/3| < 1/12 := by
  convert exercise_8_3_1 one_pos (by norm_num : 2*(1:ℝ) < (3:ℕ)) using 2 <;>
    norm_num [EulerBase,p253_l56,ExpSection,p252_l21,mon,sum_range_succ,Nat.factorial]
abbrev EulerThirdSection := @hint_8_3_1

theorem exercise_8_3_1_bounds : 8/3 < EulerBase ∧ EulerBase < 11/4 ∧
    ∀ z : ℤ, EulerBase ≠ z := by
  have t : 8/3 < EulerBase := by
    have h := (p253_l08 one_pos).2 3
    norm_num [ExpSection,p252_l21,mon,sum_range_succ,Nat.factorial] at h
    exact h
  have l : EulerBase < 11/4 := by linarith [(abs_lt.mp hint_8_3_1).2]
  refine ⟨t,l,fun z h => ?_⟩
  have a : (2:ℝ) < z := by linarith
  have b : (z:ℝ) < 3 := by linarith
  have : 2 < z := by exact_mod_cast a
  have : z < 3 := by exact_mod_cast b
  omega
abbrev EulerBetweenConsecutiveIntegers := @exercise_8_3_1_bounds

theorem hint_8_3_2 (q : 9 ≤ n) :
    2/((n+1).factorial:ℝ) < 0.0000006 ∧ (0.0000006:ℝ) < 0.000005 := by
  have t : (3628800:ℝ) ≤ (n+1).factorial := by
    exact_mod_cast (show 3628800 ≤ (n+1).factorial from
      (by norm_num [Nat.factorial] : 3628800 ≤ Nat.factorial 10).trans
        (Nat.factorial_le (by omega)))
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith),by norm_num⟩
abbrev NinthSectionRemainder := @hint_8_3_2

theorem exercise_8_3_2 : |EulerBase-2.71828| < 0.000005 := by
  have a := exercise_8_3_1 one_pos (by norm_num : 2*(1:ℝ) < (9:ℕ))
  norm_num [ExpSection,p252_l21,sum_range_succ,mon,Nat.factorial] at a
  unfold EulerBase p253_l56
  rw [abs_lt] at a ⊢
  constructor <;> linarith
abbrev EulerFiveDecimalPlaces := @exercise_8_3_2

lemma sectionTaylor (n : ℕ) (x : ℝ) : p196_l21 expJet n 0 x = ExpSection n x := by
  simp [p196_l21,expJet,ExpSection,p252_l21,mon,div_eq_mul_inv,mul_comm]

theorem exercise_8_3_3 (h : 0 ≤ x) (l : x ≤ a) (q : 1 ≤ n) :
    ExpSection n x ≤ exp x ∧ exp x ≤ ExpSection (n-1) x + exp a * mon n x := by
  refine ⟨sum_le_exp_of_nonneg h _,?_⟩
  have v := errorBound expOrders (n-1) (a := 0) (x := x) (exp_pos a).le
    (fun t ht => by
      rw [uIoo, min_eq_left h,max_eq_right h] at ht
      rw [expJet,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (ht.2.le.trans l))
  rw [p196_l30,sectionTaylor,expJet,Nat.sub_add_cancel q,sub_zero,abs_of_nonneg h] at v
  unfold mon; linarith [(abs_le.mp v).2]
abbrev ExponentialTaylorSandwich := @exercise_8_3_3

theorem exercise_8_3_4 (h : 2 ≤ n) :
    let t := (n.factorial:ℝ)*(exp 1-expPrefix n)
    0 < t ∧ t < exp 1/(n+1:ℝ) ∧ exp 1/(n+1:ℝ) < 1 := by
  obtain ⟨c,hc,e⟩ := expandAt expOrders n (a := 0) (x := 1) zero_ne_one
  rw [uIoo_of_lt zero_lt_one] at hc
  rw [p196_l30,sectionTaylor] at e
  simp only [expJet,ExpSection,p252_l21,mon,one_pow,sub_zero,mul_one] at e
  change exp 1-expPrefix n = exp c / (n+1).factorial at e
  have l : (2:ℝ) ≤ n := by exact_mod_cast h
  dsimp only
  rw [e,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    show (n.factorial:ℝ)*(exp c/(((n:ℝ)+1)*n.factorial)) = exp c/(n+1:ℝ) by field_simp]
  exact ⟨by positivity,div_lt_div_of_pos_right (exp_lt_exp.mpr hc.2) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [exp_one_lt_three])⟩
abbrev SharpFactorialTailGap := @exercise_8_3_4

theorem exercise_8_3_4_irrational : Irrational EulerBase := by
  rintro ⟨r,h⟩
  let n := r.den+2
  obtain ⟨k,q⟩ := Nat.dvd_factorial (show 0 < r.den from r.den_pos)
    (show r.den ≤ n by unfold n; omega)
  have t : (n.factorial:ℝ)*exp 1 = ((k:ℤ)*r.num:ℤ) := by
    change (r:ℝ) = exp 1 at h
    rw [← h,q,Rat.cast_def]
    push_cast
    have := r.den_pos
    field_simp
  obtain ⟨j,u⟩ := integralPrefix n
  obtain ⟨v,w,l⟩ := exercise_8_3_4 (n := n) (by unfold n; omega)
  have z := w.trans l
  rw [mul_sub,t,u] at v z
  have : 0 < (k:ℤ)*r.num-j := by exact_mod_cast v
  have : (k:ℤ)*r.num-j < 1 := by exact_mod_cast z
  omega
abbrev EulerIrrationalByScaledGap := @exercise_8_3_4_irrational

abbrev logPoly (n : ℕ) (x : ℝ) := ∑ k ∈ range n, (-1:ℝ)^k*x^(k+1)/((k:ℝ)+1)
theorem exercise_8_3_5_geom (h : 0 ≤ x) (n : ℕ) :
    1/(x+1) = ∑ k ∈ range n, (-x)^k + (-x)^n/(1+x) := by
  rw [add_comm 1 x]; field_simp; nlinarith [geom_sum_mul (-x) n]
abbrev FiniteReciprocalExpansion := @exercise_8_3_5_geom

theorem hint_8_3_5 (h : 0 ≤ x) (n : ℕ) :
    0 ≤ x^n/(1+x) ∧ x^n/(1+x) ≤ x^n :=
  ⟨by positivity,div_le_self (by positivity) (by linarith)⟩
abbrev LogKernelSandwich := @hint_8_3_5

lemma logPolyD (n : ℕ) (x : ℝ) :
    HasDerivAt (logPoly n) (∑ k ∈ range n, (-x)^k) x := by
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pow (i+1) x).const_mul ((-1:ℝ)^i)).div_const ((i:ℝ)+1) using 1 <;> try rfl
  rw [neg_eq_neg_one_mul x,mul_pow]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp

theorem exercise_8_3_5_integral (h : 0 ≤ x) (n : ℕ) :
    Oriented (fun t => (-t)^n/(1+t)) 0 x ∧
    log (x+1) = logPoly n x + J (fun t => (-t)^n/(1+t)) 0 x := by
  rcases h.eq_or_lt with rfl|h
  · exact ⟨Or.inl rfl,by simp [logPoly,J]⟩
  have t : HasR (fun t => (-t)^n/(1+t)) 0 x (log (x+1)-logPoly n x) := by
    have C : ContinuousOn (fun t : ℝ => (-t)^n/(1+t)) (Icc 0 x) :=
      (by fun_prop : ContinuousOn (fun t : ℝ => (-t)^n) (Icc 0 x)).div
        (by fun_prop) (fun t ht => by linarith [ht.1])
    have d : Relative (fun t => log (t+1)-logPoly n t) (fun t => (-t)^n/(1+t)) (Icc 0 x) := by
      intro t ht
      have D := (((hasDerivAt_id' t).add_const 1).log (by linarith [ht.1])).sub (logPolyD n t)
      convert D.hasDerivWithinAt using 1 <;> try rfl
      linarith [exercise_8_3_5_geom ht.1 n]
    simpa [show logPoly n 0 = 0 by simp [logPoly]] using noExceptions h C d
  exact ⟨Or.inr (by rw [min_eq_left h.le,max_eq_right h.le]; exact ⟨_,t⟩),
    by rw [HasR.val h t]; ring⟩
abbrev LogIntegralRemainder := @exercise_8_3_5_integral

theorem exercise_8_3_5_bound (h : 0 ≤ x) (n : ℕ) :
    |log (x+1)-logPoly n x| ≤ x^(n+1)/((n:ℝ)+1) := by
  rcases h.eq_or_lt with rfl|h
  · simp [logPoly]
  rw [add_comm x,logPoly,← p198_l46]
  exact (exercise_6_4_11_corrected n h).le
abbrev LogTruncationIncludingZero := @exercise_8_3_5_bound

theorem exercise_8_3_6_values :
    |log 1.1-0.0953| < 0.00005 ∧ |log 1.4-0.3365| < 0.00005 := by
  have a := abs_le.mp (exercise_8_3_5_bound (by norm_num : (0:ℝ) ≤ 0.1) 5)
  have b := abs_le.mp (exercise_8_3_5_bound (by norm_num : (0:ℝ) ≤ 0.4) 11)
  rw [show (0.1:ℝ)+1 = 1.1 by norm_num] at a
  rw [show (0.4:ℝ)+1 = 1.4 by norm_num] at b
  norm_num [logPoly,sum_range_succ] at a b
  rw [abs_lt,abs_lt]; constructor <;> constructor <;> linarith
abbrev TwoLogFourPlaceValues := @exercise_8_3_6_values

theorem exercise_8_3_6_cutoff (n : ℕ) :
    (1/((n:ℝ)+1) < 0.00005 ↔ 19999 < n) ∧
    (19999 < n → |log 2-logPoly n 1| < 0.00005) := by
  have q : 1/((n:ℝ)+1) < 0.00005 ↔ 19999 < n := by
    rw [div_lt_iff₀ (by positivity)]
    constructor
    · intro h; exact_mod_cast (show (19999:ℝ) < n by linarith)
    · intro h; have hn : (19999:ℝ) < n := by exact_mod_cast h
      linarith
  refine ⟨q,fun h => ?_⟩
  have t := exercise_8_3_5_bound zero_le_one n
  rw [one_pow,one_add_one_eq_two] at t
  exact t.trans_lt (q.mpr h)
abbrev LogTwoDirectCutoff := @exercise_8_3_6_cutoff

theorem exercise_8_3_7 : log (EulerBase/2) = 1-log 2 ∧ |log 2-0.6931| < 0.00005 := by
  have t : log (exp 1/2) = 1-log 2 := by rw [log_div (exp_pos _).ne' (by norm_num),log_exp]
  have l := log_le_log (by norm_num : (0:ℝ) < 0.3591409+1)
    (show 0.3591409+1 ≤ exp 1/2 by linarith [exp_one_gt_d9])
  have u := log_le_log (by positivity : (0:ℝ) < exp 1/2)
    (show exp 1/2 ≤ 0.359141+1 by linarith [exp_one_lt_d9])
  have a := abs_le.mp (exercise_8_3_5_bound (by norm_num : (0:ℝ) ≤ 0.3591409) 12)
  have b := abs_le.mp (exercise_8_3_5_bound (by norm_num : (0:ℝ) ≤ 0.359141) 12)
  norm_num [logPoly,sum_range_succ] at a b l u
  exact ⟨t,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
abbrev LogTwoFromEulerHalf := @exercise_8_3_7

end
end Bartle.RealAnalysis.Chapter08
