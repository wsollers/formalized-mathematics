import Trench.IntroductionToRealAnalysis.Chapter04.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Lebl.BasicAnalysis1.Chapter02 Filter Set Real
open scoped Topology
variable {x y : ℕ → ℝ} {a b r : ℝ}

-- @202:4-5 NonnegativeTailLimit
theorem exercise_4_1_1 (h : ∀ᶠ n in atTop, 0 ≤ x n) (t : Lim x a) : 0 ≤ a :=
  le_of_tendsto_of_tendsto tendsto_const_nhds t h
-- @202:6-8 VanishingAbsoluteError
abbrev exercise_4_1_2_a := @p067_l70
-- @202:9-11 TailErrorSqueeze
theorem exercise_4_1_2_b (h : ∀ᶠ n in atTop, |x n-a| ≤ y n) (t : Lim y 0) : Lim x a :=
  p067_l70.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => abs_nonneg _) h)

def Eps (x : ℕ → ℝ) (a : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |x n-a| < ε
lemma epsBound {w : ℕ → ℝ} (t : Lim w 0) (h : ∀ᶠ n in atTop, |x n-a| ≤ w n) : Eps x a := by
  intro ε p
  exact eventually_atTop.mp ((h.and (t.eventually (gt_mem_nhds p))).mono fun _ z => z.1.trans_lt z.2)

lemma invN : Lim (fun n => 1/(n:ℝ)) 0 := by
  simpa [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

-- @202:12-16 TwoPlusReciprocalTolerance
theorem exercise_4_1_3_a : Eps (fun n => 2+1/((n:ℝ)+1)) 2 :=
  epsBound example_2_1_4 (Eventually.of_forall fun n => by
    simp [reciprocal,idx,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)])
-- @202:12-18 ShiftRatioTolerance
theorem exercise_4_1_3_b (a b : ℝ) : Eps (fun n => (a+n)/(b+n)) 1 := by
  apply epsBound (show Lim (fun n => 2*|a-b| * (1/(n:ℝ))) 0 by
    simpa using invN.const_mul (2*|a-b|))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max 0 (-2*b)))] with n hn
  obtain ⟨p,q⟩ := max_lt_iff.mp hn
  have d : 0 < b+n := by linarith
  rw [show (a+n)/(b+n)-1 = (a-b)/(b+n) by field_simp; ring, abs_div,abs_of_pos d,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ d p]
  nlinarith [mul_nonneg (abs_nonneg (a-b)) (show 0 ≤ 2*b+n by linarith)]
-- @202:12-21 OscillatingSineTolerance
theorem exercise_4_1_3_c : Eps (fun n => 1/(n:ℝ)*sin (n*π/4)) 0 := by
  apply epsBound invN
  filter_upwards with n
  rw [sub_zero,abs_mul,abs_of_nonneg (show 0 ≤ 1/(n:ℝ) by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

lemma rootInv : Lim (fun n => 1/√(n:ℝ)) 0 := by
  simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝 0))

-- @202:22-26 RootPerturbedDenominatorTolerance
theorem exercise_4_1_4_a : Eps (fun n => (n:ℝ)/(2*n+√(n+1))) (1/2) := by
  apply epsBound rootInv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have q : √((n:ℝ)+1) ≤ 2*√(n:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),sq_sqrt (show (0:ℝ) ≤ n by positivity),
      sqrt_nonneg (n:ℝ),sqrt_nonneg ((n:ℝ)+1)]
  have d : 0 < 2*(n:ℝ)+√(n+1) := by positivity
  rw [abs_sub_comm,show 1/2-(n:ℝ)/(2*n+√(n+1)) = √(n+1)/(2*(2*n+√(n+1))) by field_simp; ring,
    abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right q (sqrt_nonneg (n:ℝ)),
    sq_sqrt (show (0:ℝ) ≤ n by positivity),sqrt_nonneg ((n:ℝ)+1)]

-- @202:22-28 QuadraticQuotientTolerance
theorem exercise_4_1_4_b : Eps (fun n => ((n:ℝ)^2+2*n+2)/(n^2+n)) 1 := by
  apply epsBound (show Lim (fun n => 2*(1/(n:ℝ))) 0 by simpa using invN.const_mul 2)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have q : 0 < (n:ℝ)^2+n := by positivity
  rw [div_sub_one q.ne',show (n:ℝ)^2+2*n+2-(n^2+n) = n+2 by ring,
    abs_of_pos (by positivity),← mul_div_assoc,div_le_div_iff₀ q p]; nlinarith

-- @202:22-30 RootDampedSineTolerance
theorem exercise_4_1_4_c : Eps (fun n => sin n/√(n:ℝ)) 0 := by
  apply epsBound rootInv
  filter_upwards with n
  rw [sub_zero,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sqrt_nonneg _)

-- @202:22-33 RationalizedRootTolerance
theorem exercise_4_1_4_d : Eps (fun n => √((n:ℝ)^2+n)-n) (1/2) := by
  apply epsBound invN
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  set t := √((n:ℝ)^2+n)
  have h : t^2 = (n:ℝ)^2+n := sq_sqrt (by positivity)
  have q : 0 ≤ t := sqrt_nonneg _
  have e : 0 < (n:ℝ)+1/2+t := by positivity
  rw [abs_sub_comm,show 1/2-(t-n) = (1/4)/((n:ℝ)+1/2+t) by
    rw [eq_div_iff e.ne']; nlinarith,abs_of_pos (by positivity),div_le_div_iff₀ e p]
  linarith

-- @564:95-95 QuadraticAnswerRefuted
theorem answer_4_1_4_b_counterexample : ¬ Eps (fun n => ((n:ℝ)^2+2*n+2)/(n^2+n)) (1/2) :=
  fun h => (by norm_num : (1:ℝ) ≠ 1/2) (tendsto_nhds_unique
    (definition_2_1_2.mpr exercise_4_1_4_b) (definition_2_1_2.mpr h))
-- @564:96-97 RootSineAnswerRefuted
theorem answer_4_1_4_c_counterexample : ¬ Eps (fun n => sin n/√(n:ℝ)) (1/2) :=
  fun h => (by norm_num : (0:ℝ) ≠ 1/2) (tendsto_nhds_unique
    (definition_2_1_2.mpr exercise_4_1_4_c) (definition_2_1_2.mpr h))

-- @195:54-77 DampedSineAndShiftedFraction
theorem example_4_1_9 :
    Lim (fun n => 1/(n:ℝ)*sin (n*π/4)+2*(1+3/n)/(1+1/n)) 2 := by
  have h : Lim (fun n => 1+3/(n:ℝ)) 1 := by
    simpa [div_eq_mul_inv] using (invN.const_mul 3).const_add 1
  simpa using (definition_2_1_2.mpr exercise_4_1_3_c).add
    ((h.const_mul 2).div (invN.const_add 1) (by norm_num))

-- @196:3-24 LogRootRatio
theorem example_4_1_10 : Lim (fun n => ((n:ℝ)/2+log n)/(3*n+4*√n)) (1/6) := by
  have h := (example_4_1_6.const_add (1/2)).div ((rootInv.const_mul 4).const_add 3) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have e : 1/√(n:ℝ) = √(n:ℝ)/n := by field_simp; nlinarith [sq_sqrt p.le]
  dsimp only [Pi.div_apply]
  rw [one_div] at e
  rw [e]; field_simp

-- @202:34-36 FixedThresholdExactlyConstantTail
theorem exercise_4_1_5 :
    (∃ N, ∀ ε : ℝ, 0 < ε → ∀ n ≥ N, |x n-a| < ε) ↔ ∀ᶠ n in atTop, x n = a := by
  rw [eventually_atTop]
  exact ⟨fun ⟨N,h⟩ => ⟨N,fun n hn => by
    by_contra d; exact lt_irrefl _ (h _ (abs_pos.mpr (sub_ne_zero.mpr d)) n hn)⟩,
    fun ⟨N,h⟩ => ⟨N,fun ε e n hn => by simpa [h n hn]⟩⟩
-- @202:37-38 AbsoluteValueLimit
abbrev exercise_4_1_6 := @proposition_2_2_7
-- @202:39-41 SmallDifferenceTransfer
theorem exercise_4_1_7 (t : Lim x a) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |x n-y n| < ε) :
    Lim y a := by
  have u : Lim (x-y) 0 := definition_2_1_2.mpr fun ε p =>
    eventually_atTop.mp (by simpa using h ε p)
  simpa using t.sub u
-- @202:42-43 MonotoneProofCompletion
abbrev exercise_4_1_8 := @theorem_4_1_6_b

lemma decreasingPositive (p : ∀ n, 0 ≤ x n) (s : ∀ n, x (n+1) ≤ x n) : conv x :=
  ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le s) ⟨0,by rintro _ ⟨n,rfl⟩; exact p n⟩⟩

-- @202:44-48 MonotoneShiftRatio
theorem exercise_4_1_9_a (a : ℝ) (p : 0 < b) : conv (fun n => (a+n)/(b+n)) := by
  have m : Antitone (fun n : ℕ => 1/(b+n)) := by
    intro i j h; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨l,t⟩ := decreasingPositive (x := fun n => 1/(b+n)) (fun n => by positivity)
    (fun n => m (Nat.le_succ n))
  refine ⟨_,((t.const_mul (a-b)).const_add 1).congr' (Eventually.of_forall fun n => ?_)⟩
  field_simp; ring

-- @202:44-50 FactorialOverSelfPowers
theorem exercise_4_1_9_b : conv (fun n => (n.factorial:ℝ)/(n:ℝ)^n) := by
  apply decreasingPositive (fun _ => by positivity)
  intro n
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,mul_comm ((↑(n+1 : ℕ)):ℝ)]
  rw [mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity)
    (by cases n <;> first | positivity | simp) (by gcongr; omega)

-- @202:44-54 SaturatedPowersMonotone
theorem exercise_4_1_9_c (p : 0 < r) : conv (fun n => r^n/(1+r^n)) := by
  rcases le_total r 1 with h|h
  · apply decreasingPositive (fun _ => by positivity)
    intro n; rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    nlinarith [mul_le_of_le_one_right (pow_nonneg p.le n) h]
  · have m : Monotone (fun n : ℕ => r^n/(1+r^n)) := by
      intro i j e; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_right₀ h e]
    exact ⟨_,tendsto_atTop_ciSup m ⟨1,by
      rintro _ ⟨n,rfl⟩; exact (div_le_one (by positivity)).mpr (by linarith)⟩⟩

-- @202:44-57 NormalizedCentralBinomialMonotone
theorem exercise_4_1_9_d :
    conv (fun n => ((2*n).factorial:ℝ)/(2^(2*n)*(n.factorial:ℝ)^2)) := by
  apply decreasingPositive (fun _ => by positivity)
  intro n
  rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ,pow_succ]
  push_cast
  have f : (0:ℝ) < (2*n).factorial := by positivity
  have g : (0:ℝ) < n.factorial := by positivity
  field_simp; nlinarith

-- @202:58-60 IteratedArctangent
theorem exercise_4_1_10 (p : 0 < x 0) (s : ∀ n, x (n+1) = arctan (x n)) : conv x := by
  have h (n) : 0 < x n := by
    induction n with
    | zero => exact p
    | succ n ih => rw [s]; exact arctan_pos.mpr ih
  exact decreasingPositive (fun n => (h n).le) fun n => by
    rw [s]; simpa using (lt_tan (arctan_pos.mpr (h n)) (arctan_lt_pi_div_two _)).le

section
variable (p : 0 < a) (q : 0 < x 0) (s : ∀ n, x (n+1) = (1/2)*(x n+a/x n))
include p q s
lemma newtonData : (∀ n, √a ≤ x (n+1)) ∧ Antitone (Tail x 1) ∧ Lim x (√a) := by
  have h (n) : 0 < x n := by
    induction n with
    | zero => exact q
    | succ n ih => rw [s]; positivity
  exact (newtonPositive p q fun n => by rw [s,newton]; have := h n; field_simp; ring).2
-- @202:61-74 NewtonLowerBarrier
theorem exercise_4_1_11_a : ∀ n, √a ≤ x (n+1) := (newtonData p q s).1
-- @202:75-76 NewtonDecreasingAfterFirst
theorem exercise_4_1_11_b : Antitone (Tail x 1) := (newtonData p q s).2.1
-- @202:77-78 NewtonHasLimit
theorem exercise_4_1_11_c : conv x := ⟨_,(newtonData p q s).2.2⟩
-- @202:79-80 NewtonLimitValue
theorem exercise_4_1_11_d : Lim x (√a) := (newtonData p q s).2.2
end
-- @202:81-83 MonotoneEscape
abbrev exercise_4_1_12 := @proposition_2_3_10
-- @202:84-85 TailSamplingProof
abbrev exercise_4_1_13 := @theorem_4_1_7

lemma sample {f : ℝ → ℝ} {F : Filter ℝ} (t : Tendsto f atTop F) :
    Tendsto (fun n : ℕ => f n) atTop F :=
  theorem_4_1_7 t (Eventually.of_forall fun _ => rfl)

-- @203:3-7 SampleShiftRatio
theorem exercise_4_1_14_a (a : ℝ) (p : 0 < b) : Lim (fun n => (a+n)/(b+n)) 1 := by
  apply sample (f := fun z => (a+z)/(b+z))
  have h : Tendsto (fun z : ℝ => b+z) atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left p.le) tendsto_id
  have t := ((tendsto_inv_atTop_zero.comp h).const_mul (a-b)).const_add 1
  simp only [mul_zero,add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp only [Function.comp_apply]; field_simp; ring
-- @203:3-9 SampleCosine
theorem exercise_4_1_14_b : Lim (fun n => cos (1/(n:ℝ))) 1 := by
  simpa [one_div] using sample ((continuous_cos.tendsto 0).comp tendsto_inv_atTop_zero)
-- @203:3-11 SampleSineQuotient
theorem exercise_4_1_14_c : Lim (fun n => (n:ℝ)*sin (1/n)) 1 := by
  apply sample (f := fun z => z*sin (1/z))
  have t := (continuous_sinc.tendsto 0).comp tendsto_inv_atTop_zero
  rw [sinc_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp [sinc_of_ne_zero (inv_ne_zero hz.ne'),one_div,div_eq_mul_inv,mul_comm]
-- @203:3-12 SampleLogMinusLinear
theorem exercise_4_1_14_d : Tendsto (fun n : ℕ => log n-n) atTop atBot := by
  apply sample (f := fun z => log z-z)
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  filter_upwards [logRatio.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop (0:ℝ)] with z h p
  change log z-z ≤ -(z/2); linarith [(div_lt_iff₀ p).mp h]
-- @203:3-13 SampleLogDifference
theorem exercise_4_1_14_e : Lim (fun n => log (n+1)-log ((n:ℝ)-1)) 0 := by
  apply sample (f := fun z => log (z+1)-log (z-1))
  have t : Tendsto (fun z : ℝ => z-1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have u := (((tendsto_inv_atTop_zero.comp t).const_mul 2).const_add 1).log (by norm_num)
  norm_num at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z p
  rw [← log_div (by positivity) (by linarith)]; congr 1; field_simp; ring

abbrev NonnegativeTailLimit := @exercise_4_1_1 -- 202:4-5
abbrev VanishingAbsoluteError := @exercise_4_1_2_a -- 202:6-8
abbrev TailErrorSqueeze := @exercise_4_1_2_b -- 202:9-11
abbrev TwoPlusReciprocalTolerance := @exercise_4_1_3_a -- 202:12-16
abbrev ShiftRatioTolerance := @exercise_4_1_3_b -- 202:12-18
abbrev OscillatingSineTolerance := @exercise_4_1_3_c -- 202:12-21
abbrev RootPerturbedDenominatorTolerance := @exercise_4_1_4_a -- 202:22-26
abbrev QuadraticQuotientTolerance := @exercise_4_1_4_b -- 202:22-28
abbrev RootDampedSineTolerance := @exercise_4_1_4_c -- 202:22-30
abbrev RationalizedRootTolerance := @exercise_4_1_4_d -- 202:22-33
abbrev QuadraticAnswerRefuted := @answer_4_1_4_b_counterexample -- 564:95-95
abbrev RootSineAnswerRefuted := @answer_4_1_4_c_counterexample -- 564:96-97
abbrev DampedSineAndShiftedFraction := @example_4_1_9 -- 195:54-77
abbrev LogRootRatio := @example_4_1_10 -- 196:3-24
abbrev FixedThresholdExactlyConstantTail := @exercise_4_1_5 -- 202:34-36
abbrev AbsoluteValueLimit := @exercise_4_1_6 -- 202:37-38
abbrev SmallDifferenceTransfer := @exercise_4_1_7 -- 202:39-41
abbrev MonotoneProofCompletion := @exercise_4_1_8 -- 202:42-43
abbrev MonotoneShiftRatio := @exercise_4_1_9_a -- 202:44-48
abbrev FactorialOverSelfPowers := @exercise_4_1_9_b -- 202:44-50
abbrev SaturatedPowersMonotone := @exercise_4_1_9_c -- 202:44-54
abbrev NormalizedCentralBinomialMonotone := @exercise_4_1_9_d -- 202:44-57
abbrev IteratedArctangent := @exercise_4_1_10 -- 202:58-60
abbrev NewtonLowerBarrier := @exercise_4_1_11_a -- 202:61-74
abbrev NewtonDecreasingAfterFirst := @exercise_4_1_11_b -- 202:75-76
abbrev NewtonHasLimit := @exercise_4_1_11_c -- 202:77-78
abbrev NewtonLimitValue := @exercise_4_1_11_d -- 202:79-80
abbrev MonotoneEscape := @exercise_4_1_12 -- 202:81-83
abbrev TailSamplingProof := @exercise_4_1_13 -- 202:84-85
abbrev SampleShiftRatio := @exercise_4_1_14_a -- 203:3-7
abbrev SampleCosine := @exercise_4_1_14_b -- 203:3-9
abbrev SampleSineQuotient := @exercise_4_1_14_c -- 203:3-11
abbrev SampleLogMinusLinear := @exercise_4_1_14_d -- 203:3-12
abbrev SampleLogDifference := @exercise_4_1_14_e -- 203:3-13

end Trench.IntroductionToRealAnalysis.Chapter04
