import Bartle.RealAnalysis.Chapter07.AlgebraicDecimals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real Finset

def cycleD (f g : ℝ → ℝ) : Jet
  | 0 => f
  | 1 => g
  | k+2 => fun x => -cycleD f g k x

theorem cycleSmooth {f g : ℝ → ℝ} (D : ∀ x, HasDerivAt f (g x) x)
    (E : ∀ x, HasDerivAt g (-f x) x) (n : ℕ) : SmoothSegment (cycleD f g) n 0 4 := by
  have h (k : ℕ) (x : ℝ) : HasDerivAt (cycleD f g k) (cycleD f g (k+1) x) x := by
    induction k using Nat.twoStepInduction with
    | zero => exact D x
    | one => exact E x
    | more k ih _ => exact ih.neg
  exact ⟨fun k _ x _ => (h k x).continuousAt.continuousWithinAt,fun k _ x _ => h k x⟩

theorem cycleError {D : Jet} {n : ℕ} (H : SmoothSegment D n 0 4)
    (B : ∀ x, |D (n+1) x| ≤ 1) (x : ℝ) (i : x ∈ Icc (0:ℝ) 4) :
    |D 0 x-p196_l21 D n 0 x| ≤ x^(n+1)/(n+1).factorial := by
  rcases i.1.eq_or_lt with e|p
  · simp [← e,evalCenter]
  obtain ⟨c,_,h⟩ := theorem_6_4_1_corrected H (by norm_num) i p.ne
  rw [h,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial),
    sub_zero,abs_of_pos (by positivity : 0 < x^(n+1))]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (B c)
    (by positivity : (0:ℝ) ≤ (n+1).factorial)) (by positivity : 0 ≤ x^(n+1))).trans_eq (by ring)

abbrev series (a : ℕ → ℝ) (q : ℕ → ℕ) (N : ℕ) (x : ℝ) :=
  ∑ k ∈ range N, a k*x^(q k)
abbrev result (a : ℕ → ℝ) (q : ℕ → ℕ) (N : ℕ) :=
  ∑ k ∈ range N, a k/((q k:ℝ)+1)

theorem seriesValue (a : ℕ → ℝ) (q : ℕ → ℕ) (N : ℕ) :
    HasR (series a q N) 0 1 (result a q N) := by
  change HasR (fun x => ∑ k ∈ range N, a k*x^(q k)) 0 1 (result a q N)
  induction N with
  | zero => simpa [series,result] using example_7_1_3_a 0 0 1
  | succ n h =>
    simpa [series,result,sum_range_succ,div_eq_mul_inv,mul_assoc] using
      theorem_7_1_4_b h (theorem_7_1_4_a (exercise_7_3_2 zero_lt_one (q n)) (a n))

theorem decimalError {f g : ℝ → ℝ} {L K d : ℝ} (U : HasR f 0 1 L) (V : HasR g 0 1 K)
    (A : |K-d| < 0.0000000048) (B : ∀ x ∈ Icc (0:ℝ) 1, |f x-g x| ≤ 0.0000000001) :
    |L-d| < 0.000000005 := by
  have W := theorem_7_1_4_c zero_lt_one (U.sub V) (example_7_1_3_a 0.0000000001 0 1)
    fun x i => (abs_le.mp (B x i)).2
  have Z := theorem_7_1_4_c zero_lt_one (example_7_1_3_a (-0.0000000001) 0 1) (U.sub V)
    fun x i => (abs_le.mp (B x i)).1
  rw [abs_lt] at A ⊢; constructor <;> linarith [A.1,A.2]

abbrev nearPi : ℝ := 3.14159265359
abbrev sineCoeff (k : ℕ) := (-1:ℝ)^k*nearPi^(2*k+1)/(2*k+1).factorial
abbrev cosineCoeff (k : ℕ) := (-1:ℝ)^k/(2*k).factorial

set_option maxHeartbeats 2000000 in
theorem sinePoly (x : ℝ) :
    p196_l21 (cycleD sin cos) 23 0 (nearPi*x) =
      x*series sineCoeff (fun k => 2*k) 12 x := by
  norm_num [p196_l21,sum_range_succ,cycleD,series,sineCoeff,Nat.factorial]
  ring

set_option maxHeartbeats 2000000 in
theorem sincEstimate : |J sinc 0 π-1.85193705| < 0.000000005 := by
  have U : HasR (fun x => π*sinc (π*x)) 0 1 (J sinc 0 π) := by
    have A := value zero_lt_one (theorem_7_2_6 zero_lt_one
      (show ContinuousOn (fun x => π*sinc (π*x)) (Icc 0 1) by fun_prop))
    have E : J (fun x => π*sinc (π*x)) 0 1 = J sinc 0 π := by
      unfold J
      rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
    rwa [E] at A
  apply decimalError U (seriesValue sineCoeff (fun k => 2*k) 12)
  · norm_num [result,nearPi,sineCoeff,sum_range_succ,Nat.factorial]
  intro x i
  have Q : |π-nearPi| ≤ 0.000000000001 := by
    unfold nearPi; rw [abs_le]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]
  rcases i.1.eq_or_lt with z|p
  · subst x
    norm_num [series,sineCoeff,sum_range_succ,nearPi,Nat.factorial] at Q ⊢
    linarith
  have H := cycleError (cycleSmooth hasDerivAt_sin hasDerivAt_cos 23)
    (fun t => by simpa [cycleD] using abs_sin_le_one t) (nearPi*x)
    ⟨by unfold nearPi; positivity,by unfold nearPi; linarith [i.2]⟩
  rw [sinePoly,cycleD] at H
  have T : (nearPi*x)^24/((24:ℕ).factorial:ℝ) ≤ 0.00000000001*x := by
    rw [mul_pow]
    have v := mul_le_of_le_one_left p.le (pow_le_one₀ p.le i.2 (n := 23))
    rw [← pow_succ] at v
    change x^24 ≤ x at v
    norm_num [nearPi,Nat.factorial]; linarith
  have W := abs_sin_sub_sin_le (π*x) (nearPi*x)
  rw [← sub_mul,abs_mul,abs_of_pos p] at W
  rw [sinc_of_ne_zero (mul_pos pi_pos p).ne',
    show π*(sin (π*x)/(π*x)) = sin (π*x)/x by field_simp [pi_pos.ne'],
    div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  apply (abs_sub_le _ (sin (nearPi*x)) _).trans
  change |_ - _| ≤ (nearPi*x)^24/(24:ℕ).factorial at H
  have T₁ := W.trans (mul_le_mul_of_nonneg_right Q p.le)
  have T₂ := H.trans T
  exact (add_le_add T₁ T₂).trans (by linarith)

theorem exercise_7_4_17 :
    |J sinc 0 π-1.85193705| < 0.000000005 ∧
    ∀ f : ℝ → ℝ, (∀ x ∈ Ioc (0:ℝ) π, f x = sin x/x) →
      HasR f 0 π (J sinc 0 π) ∧ |J f 0 π-1.85193705| < 0.000000005 := by
  refine ⟨sincEstimate,fun f h => ?_⟩
  have A := exercise_7_1_14 (f := f)
    (value pi_pos (theorem_7_2_6 pi_pos continuous_sinc.continuousOn)) (by
      apply (finite_singleton 0).subset
      rintro x ⟨i,n⟩
      exact i.1.eq_or_lt.elim (fun e => e.symm) fun p =>
        (n ((h x ⟨p,i.2⟩).trans (sinc_of_ne_zero p.ne').symm)).elim)
  exact ⟨A,by rw [HasR.val pi_pos A]; exact sincEstimate⟩

set_option maxHeartbeats 800000 in
theorem exercise_7_4_20 : |J (fun x => cos (x^2)) 0 1-0.90452424| < 0.000000005 := by
  apply decimalError (value zero_lt_one (theorem_7_2_6 zero_lt_one (by fun_prop)))
    (seriesValue cosineCoeff (fun k => 4*k) 7)
  · norm_num [result,cosineCoeff,sum_range_succ,Nat.factorial]
  intro x i
  have v : x^2 ≤ 1 := pow_le_one₀ i.1 i.2
  have H := cycleError (cycleSmooth hasDerivAt_cos (fun t => by simpa [Pi.neg_def] using (hasDerivAt_sin t).neg) 13)
    (fun t => by simpa [cycleD] using abs_cos_le_one t) (x^2) ⟨sq_nonneg _,by linarith⟩
  have W : p196_l21 (cycleD cos (fun t => -sin t)) 13 0 (x^2) =
      series cosineCoeff (fun k => 4*k) 7 x := by
    norm_num [p196_l21,cycleD,series,cosineCoeff,sum_range_succ,Nat.factorial]; ring
  rw [W,cycleD] at H
  apply H.trans
  norm_num [Nat.factorial]
  linarith [pow_le_one₀ (sq_nonneg x) v (n := 14)]

abbrev SincDecimal := @exercise_7_4_17
abbrev FresnelDecimal := @exercise_7_4_20

end
end Bartle.RealAnalysis.Chapter07
