import Bartle.RealAnalysis.Chapter09.Tests
import Bartle.RealAnalysis.Chapter09.Subseries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Digits.Defs

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real

def thirds (i : ℕ) : ℝ := if i%3 = 0 then -(1/(i:ℝ)) else 1/i
-- 386:41-41 ThirdPrefixesUnbounded
theorem hint_9_2_14 : Tendsto (fun n => ps thirds (3*n)) atTop atTop := by
  have g (n : ℕ) : p082_l26 n/3 ≤ ps thirds (3*n) := by
    induction n with
    | zero => simp [p082_l26,ps,definition_3_7_1]
    | succ n ih =>
      rw [harmStep,Nat.mul_succ,(p101_l26 _).2,(p101_l26 _).2,(p101_l26 _).2]
      simp only [thirds,if_pos (show (3*n+2+1)%3 = 0 by omega),
        if_neg (show (3*n+1+1)%3 ≠ 0 by omega),if_neg (show (3*n+1)%3 ≠ 0 by omega)]
      push_cast
      have e : 1/((n:ℝ)+1)/3 = 1/(3*n+1+1+1) := by field_simp; ring
      rw [show (3:ℝ)*n+2+1 = 3*n+1+1+1 by ring]
      linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ) < 3*n+1)
        (by linarith : (3:ℝ)*n+1 ≤ 3*n+1+1+1),
        one_div_le_one_div_of_le (by positivity : (0:ℝ) < 3*n+1+1)
          (by linarith : (3:ℝ)*n+1+1 ≤ 3*n+1+1+1)]
  exact tendsto_atTop_mono g (example_3_3_3_b.2.1.atTop_div_const (by norm_num))
-- 274:66-66 TwoPositiveOneNegative
theorem exercise_9_2_14 : divergent thirds := by
  rintro ⟨_,t⟩
  exact not_tendsto_atTop_of_tendsto_nhds
    (t.comp (show StrictMono (fun n : ℕ => 3*n) by intro i j e; change 3*i < 3*j; omega).tendsto_atTop) hint_9_2_14

-- 274:68-70 EulerConstant
abbrev p274_l69 := eulerMascheroniConstant
-- 274:68-70 EulerSequence
theorem exercise_9_2_15_a : StrictAnti eulerMascheroniSeq' ∧ (∀ n ≥ 1,
    eulerMascheroniSeq' n = p082_l26 n-log n ∧ 0 < eulerMascheroniSeq' n) ∧
    Lim eulerMascheroniSeq' p274_l69 :=
  ⟨strictAnti_eulerMascheroniSeq',fun n hn =>
    ⟨by simp [eulerMascheroniSeq',p082_l26,show n ≠ 0 by omega],
      lt_trans (by linarith [one_half_lt_eulerMascheroniConstant])
        (eulerMascheroniConstant_lt_eulerMascheroniSeq' n)⟩,tendsto_eulerMascheroniSeq'⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- 274:69-70 EulerDecimal
theorem p274_l70 : |p274_l69-0.577| < 0.0005 := by
  have a := eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
  have b := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  have e : log 2048 = 11*log 2 := by
    have g := log_pow (2:ℝ) 11
    norm_num at g
    exact g
  norm_num [eulerMascheroniSeq,eulerMascheroniSeq',harmonic,sum_range_succ,e] at a b
  unfold p274_l69; rw [abs_lt]; constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]
-- 274:72-76 EulerCancellation
theorem hint_9_2_15 (n : ℕ) (hn : 1 ≤ n) :
    evenSum recips n = eulerMascheroniSeq' (2*n)-eulerMascheroniSeq' n+log 2 := by
  rw [p104_l68,(exercise_9_2_15_a.2.1 _ (by omega)).1,(exercise_9_2_15_a.2.1 n hn).1,
    blockH,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  ring
-- 274:70-76 AlternatingEulerLimit
theorem exercise_9_2_15_b : Lim (evenSum recips) (log 2) := by
  have t := exercise_9_2_15_a.2.2
  have g := ((t.comp (show StrictMono (fun n : ℕ => 2*n) by intro i j e; change 2*i < 2*j; omega).tendsto_atTop).sub t).add_const (log 2)
  rw [sub_self,zero_add] at g
  exact g.congr' ((eventually_ge_atTop 1).mono fun n hn => (hint_9_2_15 n hn).symm)

def filteredRecip (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ℝ := if p n then 1/n else 0
-- 275:3-6 ReciprocalListing
theorem p275_l03 (p : ℕ → Prop) [DecidablePred p] {j : ℕ → ℕ} (i : Function.Injective j)
    (e : Set.range j = {n | 1 ≤ n ∧ p n}) (s : ℝ) :
    Lim (total (fun n => 1/(j n:ℝ))) s ↔ sumsTo (filteredRecip p) s := by
  have b (n) : 0 ≤ filteredRecip p n := by unfold filteredRecip; split <;> positivity
  have z : filteredRecip p 0 = 0 := by simp [filteredRecip]
  have u : filteredRecip p ∘ j = fun n => 1/(j n:ℝ) := by
    ext n
    have a : j n ∈ Set.range j := ⟨n,rfl⟩
    rw [e] at a
    exact if_pos a.2
  have v (n) (h : n ∉ Set.range j) : filteredRecip p n = 0 := by
    rw [e] at h
    by_cases g : n = 0
    · exact g ▸ z
    exact if_neg (fun l => h ⟨by omega,l⟩)
  have w : ps (filteredRecip p) = fun n => total (filteredRecip p) (n+1) := by
    ext n; rw [total,psRange,z,add_zero]
  rw [← u,positiveSum (f := filteredRecip p ∘ j) (fun n => b _),i.hasSum_iff v,sumsTo,p101_l37,w,← positiveSum b]
  exact (tendsto_add_atTop_iff_nat 1).symm

def noSix (n : ℕ) := filteredRecip (fun m => 6 ∉ Nat.digits 10 m) n
theorem noSixNonneg (n) : 0 ≤ noSix n := by unfold noSix filteredRecip; split <;> positivity

-- 386:45-47 DecimalChoices
theorem hint_9_2_16 (k : ℕ) :
    #(Ico 1 10 : Finset ℕ) = 9 ∧ #(range 10) = 10 ∧
    ∀ n ∈ Ico (10*k) (10*k+10), n%10 = 6 ↔ n = 10*k+6 := by
  refine ⟨by decide,by decide,fun n hn => ?_⟩; rw [mem_Ico] at hn; omega

theorem decade (k : ℕ) (hk : 0 < k) :
    (∑ j ∈ range 10, noSix (10*k+j)) ≤ 9/10 * noSix k := by
  have e (j) (hj : j ∈ range 10) :
      noSix (10*k+j) ≤ if j = 6 then 0 else noSix k/10 := by
    have a := mem_range.mp hj
    unfold noSix filteredRecip
    dsimp only
    simp only [Nat.digits_eq_cons_digits_div (b := 10) (n := 10*k+j) (by decide) (by omega),
      show (10*k+j)%10=j by omega,show (10*k+j)/10=k by omega]
    simp only [List.mem_cons,not_or]
    by_cases h : j = 6
    · simp [h]
    by_cases g : 6 ∈ Nat.digits 10 k
    · simp [g,h]
    simp [g,h,Ne.symm h]
    field_simp; linarith [Nat.cast_nonneg (α := ℝ) j]
  refine (sum_le_sum e).trans ?_
  norm_num [sum_range_succ]; linarith

theorem decadeSum (m : ℕ) : total noSix (10*m) =
    ∑ k ∈ range m, ∑ j ∈ range 10, noSix (10*k+j) := by
  induction m with
  | zero => simp [total]
  | succ m ih => unfold total at *; rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (n := m)]

theorem digitBound (n : ℕ) : total noSix n ≤ 70 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have first : total noSix 10 ≤ 7 := by
      norm_num [total,sum_range_succ,noSix,filteredRecip,Nat.digits_of_lt]
    have m : Monotone (total noSix) := monotone_nat_of_le_succ fun i => by
      unfold total; rw [sum_range_succ]; exact le_add_of_nonneg_right (noSixNonneg _)
    by_cases l : n ≤ 10
    · exact (m l).trans (first.trans (by norm_num))
    let k := n/10
    have e := m (show n ≤ 10*(k+1) by unfold k; omega)
    rw [decadeSum,sum_range_succ'] at e
    have b := sum_le_sum (s := range k) (fun i _ => decade (i+1) (by omega))
    rw [← mul_sum] at b
    have q := ih (k+1) (by unfold k; omega)
    unfold total at q first
    rw [sum_range_succ'] at q
    simp only [mul_zero,zero_add] at e
    linarith [noSixNonneg 0]

-- 275:3-4 OmittedSixSeries
theorem exercise_9_2_16_a : ∃ s < (80:ℝ), sumsTo noSix s := by
  have t := summable_of_sum_range_le noSixNonneg digitBound
  have e : noSix 0 = 0 := by simp [noSix,filteredRecip]
  refine ⟨_,(t.tsum_le_of_sum_range_le digitBound).trans_lt (by norm_num),?_⟩
  apply ((tendsto_add_atTop_iff_nat 1).mpr t.hasSum.tendsto_sum_nat).congr'
  filter_upwards with i; rw [psRange,e,add_zero]

theorem lastDigit (p : ℕ → Prop) [DecidablePred p] (d : ℕ) (hd : d < 10)
    (h : ∀ n, p (10*n+d)) : divergent (filteredRecip p) := by
  intro t
  have u := (orderedNonneg (x := filteredRecip p)
    (fun _ _ => by unfold filteredRecip; split <;> positivity)).mp t
  have b := u.comp_injective (i := fun n => 10*n+d) (by intro i j e; dsimp only at e; omega)
  apply example_3_7_6_b.2
  apply theorem_3_7_7_a _ (scaleSeries 20 (orderedOfSummable b))
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,filteredRecip,if_pos (h n)]
  push_cast
  exact ⟨by positivity,by field_simp; exact_mod_cast (show n*10+d ≤ n*20 by omega)⟩
-- 275:4-5 EndingSixDivergence
theorem exercise_9_2_16_b : divergent (filteredRecip (fun n => n%10 = 6)) :=
  lastDigit _ 6 (by decide) fun n => by omega
-- 275:5-6 OtherEndingsDivergence
theorem exercise_9_2_16_c : divergent (filteredRecip (fun n => n%10 ≠ 6)) :=
  lastDigit _ 1 (by decide) fun n => by omega

abbrev ThirdPrefixesUnbounded := @hint_9_2_14
abbrev TwoPositiveOneNegative := @exercise_9_2_14
abbrev EulerConstant := @p274_l69
abbrev EulerSequence := @exercise_9_2_15_a
abbrev EulerDecimal := @p274_l70
abbrev EulerCancellation := @hint_9_2_15
abbrev AlternatingEulerLimit := @exercise_9_2_15_b
abbrev DecimalChoices := @hint_9_2_16
abbrev ReciprocalListing := @p275_l03
abbrev OmittedSixSeries := @exercise_9_2_16_a
abbrev EndingSixDivergence := @exercise_9_2_16_b
abbrev OtherEndingsDivergence := @exercise_9_2_16_c

end
end Bartle.RealAnalysis.Chapter09
