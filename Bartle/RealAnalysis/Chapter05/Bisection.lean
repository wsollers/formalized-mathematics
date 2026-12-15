import Bartle.RealAnalysis.Chapter05.Intermediate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Count completed halvings from zero. An exact midpoint hit is terminal. -/
namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Real
variable {f : ℝ → ℝ} {a b c : ℝ}

abbrev mid (P : ℝ × ℝ) := (P.1+P.2)/2
def bisect (f : ℝ → ℝ) (P : ℝ × ℝ) :=
  if f (mid P) = 0 then (mid P,mid P) else
  if f (mid P) < 0 then (mid P,P.2) else (P.1,mid P)

theorem p144_l28 (l : a < b) (h : f a < 0) (k : 0 < f b) :
    let P := bisect f (a,b)
    (f (mid (a,b)) = 0 ∧ P = (mid (a,b),mid (a,b))) ∨
      (a ≤ P.1 ∧ P.2 ≤ b ∧ f P.1 < 0 ∧ 0 < f P.2 ∧ P.2-P.1 = (b-a)/2) := by
  simp only [bisect,mid]; split_ifs <;> simp_all <;> grind

theorem p144_l42 (l r : SeqR) (p : ContinuousOn f (Icc (l 0) (r 0)))
    (w : ∀ n, l n ≤ r n) (s : Antitone fun n => Icc (l n) (r n))
    (z : ∀ n, f (l n) < 0 ∧ 0 < f (r n)) (e : ∀ n, r (n+1)-l (n+1) = (r n-l n)/2) :
    ∃ c, (∀ n, c ∈ Icc (l n) (r n) ∧ r n-l n = (r 0-l 0)/2^n) ∧
      Lim l c ∧ Lim r c ∧ Lim (f ∘ l) (f c) ∧ Lim (f ∘ r) (f c) ∧ f c = 0 := by
  obtain ⟨c,_,hc⟩ := Chapter02.theorem_2_5_2 l r w s
  have W (n) : r n-l n = (r 0-l 0)/2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [e,ih,pow_succ]; ring
  have t : Lim (fun n => (r 0-l 0)/2^n) 0 := by
    simpa [div_eq_mul_inv,inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (r 0-l 0)
  have u : Lim l c := smallError t (Eventually.of_forall fun n => by
    rw [← W,abs_of_nonpos (sub_nonpos.mpr (hc n).1)]; linarith [(hc n).2])
  have v : Lim r c := smallError t (Eventually.of_forall fun n => by
    rw [← W,abs_of_nonneg (sub_nonneg.mpr (hc n).2)]; linarith [(hc n).1])
  have H := (theorem_5_1_3 (hc 0)).mp (p _ (hc 0))
  have U := H l (fun n _ => s (Nat.zero_le n) (left_mem_Icc.mpr (w n))) u
  have V := H r (fun n _ => s (Nat.zero_le n) (right_mem_Icc.mpr (w n))) v
  exact ⟨c,fun n => ⟨hc n,W n⟩,u,v,U,V,le_antisymm
    (le_of_tendsto U (Eventually.of_forall fun n => (z n).1.le))
    (ge_of_tendsto V (Eventually.of_forall fun n => (z n).2.le))⟩

theorem p145_l08 (n : ℕ) (h : c ∈ Icc a b) (e : b-a = 1/2^n) :
    |mid (a,b)-c| ≤ (b-a)/2 ∧ (b-a)/2 = 1/2^(n+1) := by
  exact ⟨abs_le.mpr (by unfold mid; constructor <;> linarith [h.1,h.2]),by rw [e,pow_succ]; ring⟩

abbrev expRoot (x : ℝ) := x*exp x-2
theorem p145_l16 :
    |expRoot 0.5+1.176| < 0.0005 ∧ |expRoot 0.75+0.412| < 0.0005 ∧
    |expRoot 0.875-0.099| < 0.0005 ∧ |expRoot 0.8125+0.169| < 0.0005 ∧
    |expRoot 0.84375+0.0382| < 0.00005 ∧ |expRoot 0.859375-0.0296| < 0.00005 := by
  have B (x : ℝ) (h : |x| ≤ 1) := abs_le.mp (exp_bound h (by decide : 0 < 10))
  unfold expRoot
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have t := B 0.5 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith
  · have t := B 0.75 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith
  · have t := B 0.875 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith
  · have t := B 0.8125 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith
  · have t := B 0.84375 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith
  · have t := B 0.859375 (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t; rw [abs_lt]; constructor <;> linarith

theorem example_5_3_6 : ContinuousOn expRoot (Icc 0 1) ∧ expRoot 0 < 0 ∧ 0 < expRoot 1 ∧
    (bisect expRoot)^[6] (0,1) = (0.84375,0.859375) ∧
    ∃ c ∈ Ioo (0:ℝ) 1, expRoot c = 0 ∧ 0.843 < c ∧ c < 0.860 ∧
      |0.8515625-c| < 0.0078125 ∧ (1:ℝ)/2^7 < 0.01 ∧ (0.01:ℝ) ≤ 1/2^6 := by
  obtain ⟨u,v,w,x,y,z⟩ := p145_l16
  rw [abs_lt] at u v w x y z
  have A : expRoot 0.5 < 0 := by linarith
  have B : expRoot 0.75 < 0 := by linarith
  have C : 0 < expRoot 0.875 := by linarith
  have D : expRoot 0.8125 < 0 := by linarith
  have E : expRoot 0.84375 < 0 := by linarith
  have F : 0 < expRoot 0.859375 := by linarith
  have p : Continuous expRoot := by unfold expRoot; fun_prop
  obtain ⟨c,hc,e⟩ := theorem_5_3_5 (by norm_num) p.continuousOn (Or.inl ⟨E,F⟩)
  refine ⟨p.continuousOn,by norm_num [expRoot],by simp [expRoot]; linarith [exp_one_gt_d9],?_,
    c,?_,e,?_,?_,?_,by norm_num,by norm_num⟩
  · have s1 : bisect expRoot (0,1) = (0.5,1) := by
      rw [bisect, show mid (0,1) = 0.5 by norm_num [mid], if_neg A.ne, if_pos A]
    have s2 : bisect expRoot (0.5,1) = (0.75,1) := by
      rw [bisect, show mid (0.5,1) = 0.75 by norm_num [mid], if_neg B.ne, if_pos B]
    have s3 : bisect expRoot (0.75,1) = (0.75,0.875) := by
      rw [bisect, show mid (0.75,1) = 0.875 by norm_num [mid], if_neg C.ne', if_neg C.not_gt]
    have s4 : bisect expRoot (0.75,0.875) = (0.8125,0.875) := by
      rw [bisect, show mid (0.75,0.875) = 0.8125 by norm_num [mid], if_neg D.ne, if_pos D]
    have s5 : bisect expRoot (0.8125,0.875) = (0.84375,0.875) := by
      rw [bisect, show mid (0.8125,0.875) = 0.84375 by norm_num [mid], if_neg E.ne, if_pos E]
    have s6 : bisect expRoot (0.84375,0.875) = (0.84375,0.859375) := by
      rw [bisect, show mid (0.84375,0.875) = 0.859375 by norm_num [mid], if_neg F.ne', if_neg F.not_gt]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,s1,s2,s3,s4,s5,s6]
  all_goals simp only [mem_Ioo,abs_lt] at hc ⊢ <;> (try constructor) <;> linarith [hc.1,hc.2]

theorem p145_l32_counterexample :
    ∃ c ∈ Ioo (0.84375:ℝ) 0.859375, expRoot c = 0 ∧ |0.859375-c| < 0.01 := by
  have B := abs_le.mp (exp_bound (by norm_num : |(0.85:ℝ)| ≤ 1) (by decide : 0 < 8))
  norm_num [Finset.sum_range_succ,Nat.factorial] at B
  have t := abs_lt.mp p145_l16.2.2.2.2.2
  have l : expRoot 0.85 < 0 := by unfold expRoot; linarith
  have r : 0 < expRoot 0.859375 := by linarith
  obtain ⟨x,h,e⟩ := theorem_5_3_5 (by norm_num) (f := expRoot) (by unfold expRoot; fun_prop) (Or.inl ⟨l,r⟩)
  exact ⟨x,⟨by linarith [h.1],h.2⟩,e,abs_lt.mpr (by constructor <;> linarith [h.1,h.2])⟩
theorem p145_l32_corrected : IsLeast {n : ℕ | (1:ℝ)/2^n < 0.01} 7 := by
  refine ⟨by norm_num,fun n hn => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((by norm_num : (0.01:ℝ) ≤ 1/2^6).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (show n ≤ 6 by omega))))) hn

theorem exercise_5_3_10 : IsLeast {n : ℕ | 0 < n ∧ (1:ℝ)/2^n < 1/10^5} 17 := by
  refine ⟨by norm_num,fun n hn => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((by norm_num : (1:ℝ)/10^5 ≤ 1/2^16).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (show n ≤ 16 by omega))))) hn.2
theorem hint_5_3_10 (n : ℕ) : ((1:ℝ)/2^n < 1/10^5 ↔ 5*log 10/log 2 < n) ∧
    5*log 10/log 2 ∈ Ioo (16.605:ℝ) 16.615 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  constructor
  · rw [one_div_lt_one_div (by positivity) (by positivity),← log_lt_log_iff (by positivity)
      (by positivity),log_pow,log_pow,div_lt_iff₀ h]; norm_num
  · rw [mem_Ioo,lt_div_iff₀ h,div_lt_iff₀ h,log_ten_eq]
    constructor <;> linarith [log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9]

abbrev HalvingRule := @p144_l28
abbrev NestedBrackets := @p144_l42
abbrev MidpointError := @p145_l08
abbrev ExponentialTable := @p145_l16
abbrev ExponentialBisection := @example_5_3_6
abbrev EarlierAccuracy := @p145_l32_counterexample
abbrev FirstCertifiedStep := @p145_l32_corrected
abbrev UnitPrecision := @exercise_5_3_10
abbrev LogThreshold := @hint_5_3_10

end
end Bartle.RealAnalysis.Chapter05
