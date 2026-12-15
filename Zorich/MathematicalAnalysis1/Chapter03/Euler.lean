import Zorich.MathematicalAnalysis1.Chapter03.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology

def coef (n i : ℕ) : ℝ := (n.choose i:ℝ)/(n:ℝ)^i
def facTerm (i : ℕ) : ℝ := 1/i.factorial
def eSum (n : ℕ) := part facTerm (n+1)

-- 123:4-69 claim BinomialEuler | Coefficients of the binomial expansion factor into shrinking linear factors.
theorem p123_l04 {n : ℕ} (hn : 0 < n) :
    (1+1/(n:ℝ))^n = part (coef n) (n+1) ∧
    ∀ i ≤ n, coef n i = facTerm i * ∏ j ∈ Finset.range i, (1-(j:ℝ)/n) := by
  constructor
  · rw [add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp [coef,div_pow,div_eq_mul_inv,mul_comm]
  intro i hi
  have t : (∏ j ∈ Finset.range i, (1-(j:ℝ)/n)) = (n.descFactorial i:ℝ)/n^i := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    calc
      _ = ∏ j ∈ Finset.range i, ((↑(n-j) : ℝ)/n) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hi)]
        field_simp <;> ring
      _ = _ := by simp [Finset.prod_div_distrib]
  rw [t,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,coef,facTerm]
  have := Nat.factorial_pos i
  field_simp

-- 123:70-101 counterexample FirstEulerEquality | Degree one gives equality; choosing the whole prefix never leaves a strict remainder.
theorem p123_l72_obstruction : (1+1/(1:ℝ))^1 = eSum 1 ∧
    ∀ n : ℕ, 0 < n → ¬ part (coef n) (n+1) < (1+1/(n:ℝ))^n := by
  constructor
  · norm_num [eSum,part,definition_3_1_18,facTerm,Finset.sum_range_succ]
  · intro n h; rw [(p123_l04 h).1]; exact lt_irrefl _

-- 123:70-101 correction EulerSandwich | Use weak bounds at n = 1 and k = n.
theorem p123_l72_corrected {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    part (coef n) (k+1) ≤ (1+1/(n:ℝ))^n ∧ (1+1/(n:ℝ))^n ≤ eSum n := by
  rw [(p123_l04 hn).1]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
    (fun _ _ _ => by unfold coef; positivity), Finset.sum_le_sum fun i _ => ?_⟩
  have b := Nat.descFactorial_le_pow n i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at b
  have := Nat.factorial_pos i
  rw [coef,facTerm,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast b

-- 123:74-98 claim EulerFixedPrefix | Pass to the limit with the number of retained factors fixed.
theorem p123_l74 (k : ℕ) : Tendsto (fun n => part (coef n) (k+1)) atTop (𝓝 (eSum k)) := by
  apply tendsto_finsetSum
  intro i hi
  have t : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range i, (1-(j:ℝ)/n)) atTop (𝓝 1) := by
    have l (j : ℕ) : Tendsto (fun n : ℕ => 1-(j:ℝ)/n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ)).const_sub 1
    simpa using tendsto_finsetProd (Finset.range i) (fun j _ => l j)
  have u := t.const_mul (facTerm i)
  rw [mul_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact ((p123_l04 (by omega : 0 < n)).2 i hn.le).symm

-- 123:97-107 claim EulerSum | The exponential series at one starts with the zeroth factorial.
theorem p123_l102 : sums facTerm (Real.exp 1) ∧ Tendsto eSum atTop (𝓝 (Real.exp 1)) := by
  have h : HasSum facTerm (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    change HasSum (fun n => facTerm n) _
    simpa [facTerm] using (Real.summable_pow_div_factorial 1).hasSum
  exact ⟨h.tendsto_sum_nat,h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

lemma eStep (n : ℕ) : eSum (n+1) = eSum n + facTerm (n+1) :=
  Finset.sum_range_succ _ _
lemma eStrict : StrictMono eSum := strictMono_nat_of_lt_succ fun n => by
  rw [eStep]; exact lt_add_of_pos_right _ (by unfold facTerm; positivity)
lemma eBelow (n : ℕ) : eSum n < Real.exp 1 :=
  (eStrict (Nat.lt_succ_self n)).trans_le (ge_of_tendsto p123_l102.2
    ((eventually_ge_atTop (n+1)).mono fun _ h => eStrict.monotone h))

def margin (n : ℕ) : ℝ := 1/(n.factorial*(n:ℝ))
def improved (n : ℕ) := eSum n + margin n

-- 123:108-124:25 claim FactorialError | Use one extra factorial in the estimate for a strict geometric bound.
theorem p123_l108 {n : ℕ} (hn : 0 < n) :
    0 < Real.exp 1-eSum n ∧ Real.exp 1-eSum n < ((n:ℝ)+2)/(n.factorial*((n:ℝ)+1)^2) ∧
    ((n:ℝ)+2)/(n.factorial*((n:ℝ)+1)^2) < margin n := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (Nat.succ_pos (n+1))
  simp only [one_pow,one_mul] at h
  change Real.exp 1 ≤ eSum (n+1)+_ at h
  rw [eStep,facTerm] at h
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  have := Nat.factorial_pos n
  refine ⟨sub_pos.mpr (eBelow n),?_,?_⟩
  · rw [sub_lt_iff_lt_add]
    refine lt_of_le_of_lt h ?_
    rw [add_assoc,add_comm _ (eSum n)]
    apply add_lt_add_right
    field_simp; nlinarith
  · unfold margin
    field_simp; nlinarith

-- 124:26-33 example EulerDecimals | A six-factorial approximation and a rational enclosure of the displayed digits.
theorem p124_l26 : |Real.exp 1-eSum 6| < 1/1000 ∧
    2.7182818284590 < Real.exp 1 ∧ Real.exp 1 < 2.7182818284591 := by
  obtain ⟨l,u⟩ := abs_le.mp Real.exp_one_near_20
  have k := p123_l108 (by decide : 0 < 6)
  rw [abs_of_pos k.1]
  exact ⟨(k.2.1.trans k.2.2).trans (by norm_num [margin,Nat.factorial]),by linarith,by linarith⟩

-- 124:34-37 claim EulerRemainder | The normalized error lies strictly inside the unit interval.
theorem p124_l34 {n : ℕ} (hn : 0 < n) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, Real.exp 1 = eSum n + θ/(n.factorial*(n:ℝ)) := by
  obtain ⟨l,u,v⟩ := p123_l108 hn
  have t := u.trans v
  have := Nat.factorial_pos n
  exact ⟨(Real.exp 1-eSum n)*(n.factorial*(n:ℝ)),
    ⟨by positivity,(lt_div_iff₀ (by positivity)).mp t⟩,by field_simp <;> ring⟩

-- 124:38-54 claim EulerIrrational | Scale by the denominator factorial and trap a positive integer below one.
theorem p124_l38 : Irrational (Real.exp 1) := by
  rintro ⟨q,hq⟩
  let n := q.den
  have p : 0 < n := q.den_pos
  have k : ∃ z : ℤ, (n.factorial:ℝ)*Real.exp 1 = z := by
    obtain ⟨d,h⟩ := Nat.dvd_factorial p le_rfl
    refine ⟨(d:ℤ)*q.num,?_⟩
    rw [← hq,Rat.cast_def,h]; push_cast
    change (n:ℝ)*d*(q.num/(n:ℝ)) = _
    field_simp
  have r (i) (hi : i ∈ Finset.range (n+1)) :
      (n.factorial:ℝ)*facTerm i = ((n.factorial / i.factorial : ℕ):ℝ) := by
    have d := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [Nat.cast_div d (by exact_mod_cast (Nat.factorial_ne_zero i)),facTerm,mul_one_div]
  let S := ∑ i ∈ Finset.range (n+1), n.factorial / i.factorial
  have hs : (n.factorial:ℝ)*eSum n = S := by
    unfold S eSum part definition_3_1_18
    rw [Finset.mul_sum,Nat.cast_sum]; exact Finset.sum_congr rfl r
  obtain ⟨z,hz⟩ := k
  obtain ⟨θ,⟨t,v⟩,e⟩ := p124_l34 p
  have j : ((z-(S:ℤ):ℤ):ℝ) = θ/n := by
    push_cast
    rw [← hz,← hs,e]
    have := Nat.factorial_pos n
    field_simp <;> ring
  have l : 0 < z-(S:ℤ) := by exact_mod_cast (show (0:ℝ) < ↑(z-(S:ℤ)) by rw [j]; positivity)
  have w : (1:ℝ) ≤ ↑(z-(S:ℤ)) := by exact_mod_cast (show 1 ≤ z-(S:ℤ) by omega)
  rw [j,le_div_iff₀ (by positivity)] at w
  linarith [show (1:ℝ) ≤ n by exact_mod_cast p]

def adjustment (i : ℕ) : ℝ := 1/(rank i*(rank i+1)*(i+2).factorial)

-- 126:58-69 exercise AcceleratedIdentity | Telescope the improvement from the first upper approximation.
theorem exercise_3_1_5_a (m : ℕ) : improved (m+1) = 3-part adjustment m := by
  induction m with
  | zero => norm_num [improved,margin,eSum,part,definition_3_1_18,facTerm,Nat.factorial,
      Finset.sum_range_succ]
  | succ m ih =>
    have s : part adjustment (m+1) = part adjustment m+adjustment m := Finset.sum_range_succ _ _
    rw [s,← sub_sub,← ih,improved,improved,eStep,margin,margin,facTerm,adjustment,rank]
    simp only [Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul]
    have := Nat.factorial_pos m
    field_simp <;> ring

-- 126:75-85 exercise AcceleratedError | Improvement factor greater than n, plus actual sixth-order errors.
theorem exercise_3_1_5_c {n : ℕ} (h : 0 < n) :
    0 < improved n-Real.exp 1 ∧ improved n-Real.exp 1 < (Real.exp 1-eSum n)/(n:ℝ) ∧
    0.00022 < Real.exp 1-eSum 6 ∧ improved 6-Real.exp 1 < 0.000006 := by
  obtain ⟨_,u,v⟩ := p123_l108 h
  have k := eBelow (n+1)
  rw [eStep,facTerm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at k
  have p : (n:ℝ)*margin n = ((n:ℝ)+1)*(1/(((n:ℝ)+1)*n.factorial)) := by
    have := Nat.factorial_pos n
    unfold margin; field_simp
  obtain ⟨_,l,_⟩ := p124_l26
  refine ⟨by unfold improved; linarith,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    unfold improved; nlinarith [mul_lt_mul_of_pos_left k (by positivity : 0 < (n:ℝ)+1)]
  all_goals norm_num [improved,eSum,part,definition_3_1_18,facTerm,margin,
    Finset.sum_range_succ,Nat.factorial]; linarith

-- 126:70-74 exercise AcceleratedEulerSum | The series of corrections sums to three minus e.
theorem exercise_3_1_5_b : sums adjustment (3-Real.exp 1) := by
  have t := p123_l102.2.comp (tendsto_add_atTop_nat 1)
  have u : Tendsto (fun n => improved (n+1)) atTop (𝓝 (Real.exp 1)) := by
    have r := ((tendsto_const_nhds (x := Real.exp 1)).sub t).div_atTop rankTop
    have w := r.const_add (Real.exp 1)
    rw [add_zero] at w
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun n => (sub_pos.mp (exercise_3_1_5_c (Nat.succ_pos n)).1).le)
      (fun n => by
        have p := (exercise_3_1_5_c (Nat.succ_pos n)).2.1
        rw [Nat.cast_succ] at p
        exact (sub_lt_iff_lt_add'.mp p).le)
  exact (u.const_sub 3).congr fun n => by rw [exercise_3_1_5_a,sub_sub_cancel]

abbrev BinomialEuler := @p123_l04
abbrev FirstEulerEquality := @p123_l72_obstruction
abbrev EulerSandwich := @p123_l72_corrected
abbrev EulerFixedPrefix := @p123_l74
abbrev EulerSum := @p123_l102
abbrev FactorialError := @p123_l108
abbrev EulerDecimals := @p124_l26
abbrev EulerRemainder := @p124_l34
abbrev EulerIrrational := @p124_l38
abbrev AcceleratedIdentity := @exercise_3_1_5_a
abbrev AcceleratedError := @exercise_3_1_5_c
abbrev AcceleratedEulerSum := @exercise_3_1_5_b

end
end Zorich.MathematicalAnalysis1.Chapter03
