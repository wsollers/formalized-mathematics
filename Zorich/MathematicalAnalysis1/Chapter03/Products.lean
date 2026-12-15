import Zorich.MathematicalAnalysis1.Chapter03.SeriesProblems
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics
variable {a b : ℕ → ℝ}

def partialProduct (a : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, a i

-- 168:54-59 definition OrderedProduct | Nonzero finite prefix limit, not unconditional multipliability.
def p168_l54 (a : ℕ → ℝ) (x : ℝ) := x ≠ 0 ∧ Tendsto (partialProduct a) atTop (𝓝 x)
abbrev productConv (a : ℕ → ℝ) := ∃ x, p168_l54 a x

lemma nonzeroFactors (h : productConv a) (n : ℕ) : a n ≠ 0 := by
  obtain ⟨x,k,t⟩ := h
  intro p
  obtain ⟨m,q,r⟩ := ((t.eventually (eventually_ne_nhds k)).and (eventually_gt_atTop n)).exists
  exact q (Finset.prod_eq_zero (Finset.mem_range.mpr r) p)

-- 168:43-46 exercise ProductLogTest | Apply log and exp to finite prefixes; positivity makes their compositions exact.
theorem exercise_3_2_7_a (p : ∀ i, 0 < a i) :
    conv (fun i => log (a i)) ↔ productConv a := by
  constructor
  · rintro ⟨s,t⟩
    refine ⟨exp s,exp_ne_zero _,t.rexp.congr fun n => ?_⟩
    simp [part,definition_3_1_18,Real.exp_sum,Real.exp_log,p,partialProduct]
  rintro ⟨s,k,t⟩
  exact ⟨log s,(t.log k).congr fun _ => Real.log_prod fun i _ => (p i).ne'⟩

lemma absSeries : conv (fun i => |a i|) ↔ Summable a := by
  rw [definition_3_1_21]
  simpa [Real.norm_eq_abs] using (summable_norm_iff (f := a))

lemma logLike (t : Tendsto a atTop (𝓝 0)) : (fun i => log (1+a i)) ~[atTop] a := by
  have k : (fun x => log (1+x)) ~[𝓝 (0:ℝ)] id := by
    apply IsLittleO.isEquivalent
    change (fun x : ℝ => log (1+x)-x) =o[𝓝 0] (fun x => x)
    simpa [Pi.sub_def,id_def] using (p165_l102 (m := 1) (by norm_num) (p165_l84 1))
  exact k.comp_tendsto t

-- 168:47-53 exercise AbsoluteLogTest | Recover small increments by exponentiating before applying limit comparison.
theorem exercise_3_2_7_b (p : ∀ i, |a i| < 1) :
    conv (fun i => |log (1+a i)|) ↔ conv (fun i => |a i|) := by
  rw [absSeries,absSeries]
  constructor
  · intro s
    have t : Tendsto a atTop (𝓝 0) := by
      have v := s.tendsto_atTop_zero.rexp.sub_const 1
      rw [exp_zero,sub_self] at v
      apply v.congr
      intro i; rw [exp_log (by linarith [(abs_lt.mp (p i)).1] : 0 < 1+a i),add_sub_cancel_left]
    exact (logLike t).summable_iff_nat.mp s
  exact fun h => (logLike h.tendsto_atTop_zero).summable_iff_nat.mpr h

-- 168:60-61 exercise NecessaryProductTest | Consecutive prefixes have ratio tending to one.
theorem exercise_3_2_8_a (h : productConv a) : Tendsto a atTop (𝓝 1) := by
  have p := nonzeroFactors h
  obtain ⟨x,k,t⟩ := h
  have r := (t.comp (tendsto_add_atTop_nat 1)).div t k
  rw [div_self k] at r
  apply r.congr
  intro n
  change partialProduct a (n+1) / partialProduct a n = a n
  simp only [partialProduct,Finset.prod_range_succ]
  exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ => p i)

-- 168:62-66 exercise PositiveProductTest | The positive-factor criterion with product convergence on the left.
theorem exercise_3_2_8_b (p : ∀ i, 0 < a i) :
    productConv a ↔ conv (fun i => log (a i)) := (exercise_3_2_7_a p).symm

lemma oneSign {u : ℕ → ℝ} (p : (∀ n, 0 ≤ u n) ∨ (∀ n, u n ≤ 0)) (s : conv u) :
    Summable u := by
  rcases p with h|h
  · exact (positiveBridge h).mp s
  obtain ⟨x,t⟩ := s
  have r : Summable (fun n => -u n) := (positiveBridge fun n => neg_nonneg.mpr (h n)).mp
    ⟨-x,by
      change Tendsto (fun k => ∑ n ∈ Finset.range k, -u n) atTop (𝓝 (-x))
      simpa only [Finset.sum_neg_distrib] using t.neg⟩
  simpa using r.neg

lemma productSmall (p : ∀ i, 1+a i ≠ 0) (s : Summable a) : productConv (fun n => 1+a n) :=
  ⟨_,tprod_one_add_ne_zero_of_summable p s.norm,
    (multipliable_one_add_of_summable s.norm).hasProd.tendsto_prod_nat⟩

-- 168:67-71 counterexample VanishingProductFactor | All increments strictly negative and summable, but the first factor is zero.
theorem exercise_3_2_8_c_obstruction : ∃ u : ℕ → ℝ, (∀ n, u n < 0) ∧ conv u ∧
    ¬productConv (fun n => 1+u n) := by
  have s := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).neg
  exact ⟨fun n => -((1/2:ℝ)^n),fun _ => by simp <;> positivity,⟨_,s.hasSum.tendsto_sum_nat⟩,
    fun k => nonzeroFactors k 0 (by simp)⟩

-- 168:67-71 correction FixedSignProduct | Exclude zero factors; any exceptional negative factors form a finite prefix.
theorem exercise_3_2_8_c_corrected (p : ∀ i, 1+a i ≠ 0)
    (h : (∀ i, 0 ≤ a i) ∨ (∀ i, a i ≤ 0)) :
    productConv (fun n => 1+a n) ↔ conv a := by
  refine ⟨?_,fun s => productSmall p (oneSign h s)⟩
  intro k
  have t : Tendsto a atTop (𝓝 0) := by simpa using (exercise_3_2_8_a k).sub_const 1
  obtain ⟨x,d,r⟩ := k
  have l : conv (fun i => log (1+a i)) :=
    ⟨log x,(r.log d).congr fun _ => Real.log_prod fun i _ => p i⟩
  have w : Summable (fun i => log (1+a i)) := by
    rcases h with u|u
    · exact oneSign (.inl fun n => log_nonneg (by linarith [u n])) l
    let v (n : ℕ) := min (log (1+a n)) 0
    have e : (fun i => log (1+a i)) =ᶠ[atTop] v := by
      filter_upwards [t.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))] with i q
      exact (min_eq_left (log_nonpos (by linarith : 0 ≤ 1+a i) (by linarith [u i]))).symm
    have j := oneSign (u := v) (.inr fun i => min_le_right _ _) ((corollary_3_1_6 e).mp l)
    exact j.congr_cofinite (by simpa [Nat.cofinite_eq_atTop] using e.symm)
  exact ⟨_,((logLike t).summable_iff_nat.mp w).hasSum.tendsto_sum_nat⟩

def oddFactor (x : ℝ) (n : ℕ) := 1+x^(2*n+1)

-- 168:72-73 exercise OddPowerProduct | The printed exponents are odd. Give the value by an absolutely convergent log series and the exact convergence domain.
theorem exercise_3_2_9_a (x : ℝ) : (productConv (oddFactor x) ↔ |x| < 1) ∧
    (|x| < 1 → p168_l54 (oddFactor x) (exp (∑' n, log (1+x^(2*n+1))))) := by
  have k (h : |x| < 1) : p168_l54 (oddFactor x) (exp (∑' n, log (1+x^(2*n+1)))) := by
    have s : Summable (fun n : ℕ => x^(2*n+1)) := by
      have t : |x^2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg x]
      simpa [pow_succ,pow_mul] using (summable_geometric_of_abs_lt_one t).mul_right x
    have p (n : ℕ) : 0 < 1+x^(2*n+1) := by
      have v : |x^(2*n+1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) h (by omega)
      linarith [(abs_lt.mp v).1]
    exact ⟨exp_ne_zero _,(Real.hasProd_of_hasSum_log p
      (Real.summable_log_one_add_of_summable s).hasSum).tendsto_prod_nat⟩
  refine ⟨⟨?_,fun p => ⟨_,k p⟩⟩,k⟩
  intro u
  have z := (exercise_3_2_8_a u).sub_const 1
  rw [sub_self] at z
  obtain ⟨n,b⟩ := (Metric.tendsto_nhds.mp z 1 one_pos).exists
  simp [Real.dist_eq,oddFactor,abs_pow] at b
  exact lt_of_not_ge fun h => b.not_ge (one_le_pow₀ h)

-- 168:72-73 claim OddPowerEvaluation | Sum first over the odd exponents to evaluate the logarithm by a Lambert series.
theorem p168_l72 {x : ℝ} (p : |x| < 1) :
    p168_l54 (oddFactor x)
      (exp (∑' k : ℕ, (-1)^k*x^(k+1)/((k+1)*(1-x^(2*(k+1)))))) := by
  let a (n k : ℕ) := (-1:ℝ)^k*(x^(2*n+1))^(k+1)/(k+1)
  have r := summable_geometric_of_lt_one (abs_nonneg x) p
  have s : Summable (Function.uncurry a) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (r.mul_of_nonneg r (fun _ => by positivity) (fun _ => by positivity))
    rintro ⟨n,k⟩
    simp only [a,Function.uncurry,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul,abs_of_pos (show (0:ℝ) < k+1 by positivity),← pow_mul,← pow_add]
    exact le_trans (div_le_self (by positivity) (by simp))
      (pow_le_pow_of_le_one (abs_nonneg _) p.le (by nlinarith))
  have row (n : ℕ) : ∑' k, a n k = log (1+x^(2*n+1)) :=
    (p165_l45 _ (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) p (by omega))).tsum_eq
  have col (k : ℕ) : ∑' n, a n k = (-1)^k*x^(k+1)/((k+1)*(1-x^(2*(k+1)))) := by
    have t : |x^(2*(k+1))| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) p (by omega)
    have b := (hasSum_geometric_of_abs_lt_one t).mul_left ((-1:ℝ)^k*x^(k+1)/(k+1))
    rw [← div_div,div_eq_mul_inv _ (1-x^(2*(k+1)))]
    apply HasSum.tsum_eq
    apply b.congr
    intro S
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [a]
    rw [← pow_mul,← pow_mul,show (2*n+1)*(k+1) = k+1+2*(k+1)*n by ring,pow_add]
    ring
  have b := s.tsum_comm
  simp_rw [row,col] at b
  rw [b]
  exact (exercise_3_2_9_a x).2 p

def cosHalf (x : ℝ) (n : ℕ) := cos (x/2^(n+1))
lemma halves (x : ℝ) : Tendsto (fun n : ℕ => x/2^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma sincDouble (x : ℝ) : sinc (2*x) = cos x*sinc x := by
  by_cases k : x = 0
  · simp [k]
  rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero k),sinc_of_ne_zero k,sin_two_mul]; ring

lemma doubleSteps {u : ℝ → ℝ} (d : ∀ x, u (2*x) = cos x*u x) (x : ℝ) (n : ℕ) :
    u x = partialProduct (cosHalf x) n*u (x/2^n) := by
  induction n with
  | zero => simp [partialProduct]
  | succ n ih =>
    rw [show partialProduct (cosHalf x) (n+1) = partialProduct (cosHalf x) n*cosHalf x n
      from Finset.prod_range_succ _ _,mul_assoc,cosHalf,← d,
      show 2*(x/2^(n+1)) = x/2^n by rw [pow_succ]; ring]
    exact ih

-- 168:74-76 exercise HalvingCosines | The prefix limit is sinc, including its zero values; the nonzero convention excludes those.
theorem exercise_3_2_9_b (x : ℝ) :
    Tendsto (partialProduct (cosHalf x)) atTop (𝓝 (sinc x)) ∧
    (productConv (cosHalf x) ↔ sinc x ≠ 0) := by
  have t := continuous_sinc.continuousAt.tendsto.comp (halves x)
  rw [sinc_zero] at t
  have h : Tendsto (partialProduct (cosHalf x)) atTop (𝓝 (sinc x)) := by
    have v := (tendsto_const_nhds (x := sinc x)).div t one_ne_zero
    rw [div_one] at v
    apply v.congr'
    filter_upwards [t.eventually (eventually_ne_nhds one_ne_zero)] with n k
    exact (div_eq_iff k).mpr (doubleSteps sincDouble x n)
  exact ⟨h,⟨fun ⟨_,k,r⟩ => (tendsto_nhds_unique h r).trans_ne k,fun k => ⟨_,k,h⟩⟩⟩

def radical (n : ℕ) := sqrtTwoAddSeries 0 (n+1)/2

-- 168:76-101 exercise VieteRadicals | Cosine half-angles identify the nested square roots and yield the reciprocal limit.
theorem exercise_3_2_9_b_viete : radical 0 = √(1/2) ∧
    (∀ n, radical (n+1) = √(1/2+radical n/2)) ∧
    Tendsto (fun n => 1/partialProduct radical n) atTop (𝓝 (π/2)) := by
  have e : radical = cosHalf (π/2) := by
    funext n
    rw [cosHalf,show (π/2)/(2^(n+1)) = π/2^(n+1+1) by rw [pow_succ _ (n+1)]; ring,
      cos_pi_over_two_pow]; rfl
  have w := (exercise_3_2_9_b (π/2)).1
  rw [← e,sinc_of_ne_zero (half_pos pi_pos).ne',sin_pi_div_two] at w
  have four : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_,?_,?_⟩
  rotate_left 2
  · simpa [Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div w (by have := pi_pos; positivity)
  · rw [show (1:ℝ)/2 = 2/4 by norm_num,Real.sqrt_div (by norm_num)]
    norm_num [radical,sqrtTwoAddSeries,four]
  intro n
  have u : 0 ≤ sqrtTwoAddSeries 0 (n+1) := by rw [sqrtTwoAddSeries]; positivity
  unfold radical
  rw [sqrtTwoAddSeries,show (1:ℝ)/2+sqrtTwoAddSeries 0 (n+1)/2/2 =
    (2+sqrtTwoAddSeries 0 (n+1))/4 by ring,Real.sqrt_div (by positivity)]
  norm_num [four]

-- 168:102-169:8 exercise SquaredSincEquation | Iterate the halving hint and use continuity at zero, with no division by cosine.
theorem exercise_3_2_9_c (u : ℝ → ℝ) :
    (u 0 = 1 ∧ (∀ x, u (2*x) = cos x^2*u x) ∧ Tendsto u puncture (𝓝 (u 0))) ↔
    u = fun x => sinc x^2 := by
  constructor
  · rintro ⟨k,d,t⟩
    funext x
    have r := (continuousAt_iff_punctured_nhds.mpr t).tendsto.comp (halves x)
    rw [k] at r
    have w := ((exercise_3_2_9_b x).1.pow 2).mul r
    rw [mul_one] at w
    apply tendsto_nhds_unique _ w
    apply tendsto_const_nhds.congr
    intro n
    change u x = partialProduct (cosHalf x) n ^ 2 * u (x/2^n)
    induction n with
    | zero => simp [partialProduct]
    | succ n ih =>
      rw [show partialProduct (cosHalf x) (n+1) = partialProduct (cosHalf x) n*cosHalf x n
        from Finset.prod_range_succ _ _,mul_pow,mul_assoc,cosHalf,← d,
        show 2*(x/2^(n+1)) = x/2^n by rw [pow_succ]; ring]
      exact ih
  rintro rfl
  exact ⟨by simp,fun x => by dsimp only; rw [sincDouble,mul_pow],
    continuousAt_iff_punctured_nhds.mp (continuous_sinc.pow 2).continuousAt⟩

abbrev OrderedProduct := @p168_l54
abbrev ProductLogTest := @exercise_3_2_7_a
abbrev AbsoluteLogTest := @exercise_3_2_7_b
abbrev NecessaryProductTest := @exercise_3_2_8_a
abbrev PositiveProductTest := @exercise_3_2_8_b
abbrev VanishingProductFactor := @exercise_3_2_8_c_obstruction
abbrev FixedSignProduct := @exercise_3_2_8_c_corrected
abbrev OddPowerProduct := @exercise_3_2_9_a
abbrev OddPowerEvaluation := @p168_l72
abbrev HalvingCosines := @exercise_3_2_9_b
abbrev VieteRadicals := @exercise_3_2_9_b_viete
abbrev SquaredSincEquation := @exercise_3_2_9_c

end
end Zorich.MathematicalAnalysis1.Chapter03
