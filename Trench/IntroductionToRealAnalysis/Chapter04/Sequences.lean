import Lebl.BasicAnalysis1.Chapter02.InfiniteLimits
import Lebl.BasicAnalysis1.Chapter02.Recursions
import Lebl.BasicAnalysis1.Chapter02.Cauchy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Lebl.BasicAnalysis1.Chapter02 Filter Set Real
open scoped Topology NNReal
variable {x y : ℕ → ℝ} {a b r : ℝ}

-- @189:4-10 TermsFromIntegerOrigin
def p189_l04 (k : ℤ) (f : ℤ → ℝ) (i : ℕ) := f (k+i)

-- @189:11-56 SequenceSamplesAndReindexing
theorem p189_l11 :
    (fun n : ℕ => 1/((n:ℝ)^2+1)) 0 = 1 ∧ ((-1:ℝ)^0 = 1) ∧
    p189_l04 3 (fun n => 1/((n:ℝ)-2)) = p189_l04 1 (fun n => 1/(n:ℝ)) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  ext n; simp [p189_l04]; ring_nf

-- @189:57-65 FirstRegularTail
theorem p189_l57 : IsLeast {k : ℕ | ∀ n ≥ k, ((n:ℝ)-1)*(n-5) ≠ 0} 6 := by
  constructor
  · intro n hn; have : (6:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  · intro k hk; by_contra! h; exact hk 5 (by omega) (by norm_num)

-- @189:68-77 FiniteSequenceCriterion
abbrev definition_4_1_1 := @definition_2_1_2

-- @190:3-8 RescaleTolerance
theorem p190_l03 (p : 0 < r) :
    Lim x a ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |x n-a| < r*ε := by
  rw [definition_2_1_2]
  exact ⟨fun t ε e => t _ (mul_pos p e),fun t ε e => by
    simpa [mul_div_cancel₀ _ p.ne'] using t (ε/r) (div_pos e p)⟩

-- @190:9-9 ConstantSequenceLimit
theorem example_4_1_1 (a : ℝ) : Lim (fun _ => a) a := tendsto_const_nhds

-- @190:10-25 TwiceIndexRatio
theorem example_4_1_2 : Lim (fun n => (2*(n:ℝ)+1)/(n+1)) 2 := by
  convert (example_2_1_4.const_sub 2) using 1
  · ext n; unfold reciprocal idx; field_simp; ring
  · norm_num

-- @190:26-37 EventuallyPositiveExamples
theorem p190_l26 : (∀ n, 0 < reciprocal n) ∧ ∀ n : ℕ, 8 ≤ n → 0 < 1-7/(n:ℝ) := by
  refine ⟨fun n => one_div_pos.mpr (idxPos n),fun n hn => ?_⟩
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

-- @190:39-191:8 UniqueSequenceLimit
abbrev theorem_4_1_2 := @proposition_2_1_6
-- @191:9-18 EscapeThresholds
abbrev p191_l09 := @definition_2_3_9

theorem quadraticEscape : Tendsto (fun n : ℕ => (n:ℝ)^2-n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

-- @191:19-39 OppositePolynomialEscapes
theorem example_4_1_3 :
    Tendsto (fun n : ℕ => (n:ℝ)/2+1/n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)-n^2) atTop atBot := by
  refine ⟨tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by positivity))
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)),?_⟩
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp quadraticEscape

-- @191:45-54 TwoSidedSequenceBounds
abbrev definition_4_1_3 := @p051_l14
-- @192:6-19 FiniteLimitBounds
abbrev theorem_4_1_4 := @proposition_2_1_7

-- @192:21-24 FourMonotonicities
theorem definition_4_1_5 :
    (Monotone x ↔ ∀ n, x n ≤ x (n+1)) ∧ (Antitone x ↔ ∀ n, x (n+1) ≤ x n) ∧
    (StrictMono x ↔ ∀ n, x n < x (n+1)) ∧ (StrictAnti x ↔ ∀ n, x (n+1) < x n) :=
  ⟨definition_2_1_9.1,definition_2_1_9.2,
    ⟨fun h n => h (Nat.lt_succ_self n),strictMono_nat_of_lt_succ⟩,
    ⟨fun h n => h (Nat.lt_succ_self n),strictAnti_nat_of_succ_lt⟩⟩

-- @192:25-39 IncreasingExtendedSupremum
theorem theorem_4_1_6_a (m : Monotone x) :
    Tendsto (liftSeq x) atTop (𝓝 (⨆ n, liftSeq x n)) :=
  tendsto_atTop_iSup (show Monotone (liftSeq x) from fun _ _ h => EReal.coe_le_coe (m h))

-- @192:25-40 DecreasingExtendedInfimum
theorem theorem_4_1_6_b (m : Antitone x) :
    Tendsto (liftSeq x) atTop (𝓝 (⨅ n, liftSeq x n)) :=
  tendsto_atTop_iInf (show Antitone (liftSeq x) from fun _ _ h => EReal.coe_le_coe (m h))

-- @192:41-193:10 ExponentialRecursion
theorem example_4_1_5 (i : x 0 = 1) (s : ∀ n, x (n+1) = 1-exp (-x n)) :
    (∀ n, x n ∈ Ioc (0:ℝ) 1) ∧ StrictAnti x ∧ conv x := by
  have h (n) : x n ∈ Ioc (0:ℝ) 1 := by
    induction n with
    | zero => simp [i]
    | succ n ih =>
      rw [s]; exact ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ih.1)),
        sub_le_self _ (exp_pos _).le⟩
  have m := strictAnti_nat_of_succ_lt (f := x) fun n => by
    rw [s]; linarith [add_one_lt_exp (neg_ne_zero.mpr (h n).1.ne')]
  exact ⟨h,m,_,tendsto_atTop_ciInf m.antitone ⟨0,by rintro _ ⟨n,rfl⟩; exact (h n).1.le⟩⟩

-- @193:14-17 SampleFunctionTail
theorem theorem_4_1_7 {α : Type*} {u : ℕ → α} {f : ℝ → α} {F : Filter α}
    (t : Tendsto f atTop F) (h : ∀ᶠ n : ℕ in atTop, f n = u n) : Tendsto u atTop F :=
  (t.comp tendsto_natCast_atTop_atTop).congr' h

theorem logRatio : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

-- @193:18-35 LogarithmOverIndex
theorem example_4_1_6 : Lim (fun n => log n/n) 0 := logRatio.comp tendsto_natCast_atTop_atTop

-- @193:36-78 ExponentialAtOne
theorem example_4_1_7 : Lim (fun n => (1+1/(n:ℝ))^n) (exp 1) :=
  tendsto_one_add_div_pow_exp 1

-- @194:3-42 GeometricLimits
theorem example_4_1_8 (r : ℝ) :
    (|r| < 1 → Lim (fun n => r^n) 0) ∧ (r = 1 → Lim (fun n => r^n) 1) ∧
    (1 < r → Tendsto (fun n : ℕ => r^n) atTop atTop) :=
  ⟨fun h => tendsto_pow_atTop_nhds_zero_of_abs_lt_one h,
    by rintro rfl; simp,tendsto_pow_atTop_atTop_of_one_lt⟩

-- @194:46-195:53 ArithmeticOfFiniteLimits
theorem theorem_4_1_8 (u : Lim x a) (v : Lim y b) :
    (∀ c : ℝ, Lim (fun n => c*x n) (c*a)) ∧ Lim (x+y) (a+b) ∧ Lim (x-y) (a-b) ∧
    Lim (x*y) (a*b) ∧ (b ≠ 0 → Lim (x/y) (a/b)) :=
  ⟨fun c => u.const_mul c,u.add v,u.sub v,u.mul v,u.div v⟩

-- @196:25-43 GeometricPrefixAndLimit
theorem example_4_1_11 (p : |r| < 1) :
    (∀ n : ℕ, ∑ j ∈ Finset.range (n+1), r^j = (1-r^(n+1))/(1-r)) ∧
    Lim (fun n => ∑ j ∈ Finset.range (n+1), r^j) (1/(1-r)) := by
  have e (n : ℕ) : ∑ j ∈ Finset.range (n+1), r^j = (1-r^(n+1))/(1-r) := by
    rw [geom_sum_eq (lt_of_le_of_lt (le_abs_self r) p).ne, ← neg_sub 1 r,
      ← neg_sub 1 (r^(n+1)), neg_div_neg_eq]
  refine ⟨e,?_⟩
  simp_rw [e]
  simpa using (((example_4_1_8 r).1 p |>.comp (tendsto_add_atTop_nat 1)).const_sub 1).div_const (1-r)

-- @196:47-197:29 FactorialBeatsEveryBase
abbrev example_4_1_12 := @FloorSemiring.tendsto_pow_div_factorial_atTop

-- @200:8-40 SequenceCauchyCriterion
theorem theorem_4_1_13 : conv x ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m-x n| < ε := by
  rw [← theorem_2_4_5,Metric.cauchySeq_iff]
  simp only [Real.dist_eq]

-- @200:41-201:48 DerivativeContraction
theorem example_4_1_14 {f : ℝ → ℝ} (d : Differentiable ℝ f) (p : r < 1)
    (h : ∀ t, |deriv f t| ≤ r) :
    (∃! z, f z = z) ∧ ∀ t, ∃ z, f z = z ∧ Lim (fun n => f^[n] t) z := by
  let k : ℝ≥0 := ⟨r,(abs_nonneg _).trans (h 0)⟩
  have c : ContractingWith k f := ⟨NNReal.coe_lt_one.mp p,
    lipschitzWith_of_nnnorm_deriv_le d (fun t => by
      change ‖deriv f t‖ ≤ r; simpa [Real.norm_eq_abs] using h t)⟩
  exact ⟨⟨_,c.fixedPoint_isFixedPt,fun _ e => c.fixedPoint_unique e⟩,
    fun t => ⟨_,c.fixedPoint_isFixedPt,c.tendsto_iterate_fixedPoint t⟩⟩

abbrev TermsFromIntegerOrigin := @p189_l04 -- 189:4-10
abbrev SequenceSamplesAndReindexing := @p189_l11 -- 189:11-56
abbrev FirstRegularTail := @p189_l57 -- 189:57-65
abbrev FiniteSequenceCriterion := @definition_4_1_1 -- 189:68-77
abbrev RescaleTolerance := @p190_l03 -- 190:3-8
abbrev ConstantSequenceLimit := @example_4_1_1 -- 190:9-9
abbrev TwiceIndexRatio := @example_4_1_2 -- 190:10-25
abbrev EventuallyPositiveExamples := @p190_l26 -- 190:26-37
abbrev UniqueSequenceLimit := @theorem_4_1_2 -- 190:39-191:8
abbrev EscapeThresholds := @p191_l09 -- 191:9-18
abbrev OppositePolynomialEscapes := @example_4_1_3 -- 191:19-39
abbrev TwoSidedSequenceBounds := @definition_4_1_3 -- 191:45-54
abbrev FiniteLimitBounds := @theorem_4_1_4 -- 192:6-19
abbrev FourMonotonicities := @definition_4_1_5 -- 192:21-24
abbrev IncreasingExtendedSupremum := @theorem_4_1_6_a -- 192:25-39
abbrev DecreasingExtendedInfimum := @theorem_4_1_6_b -- 192:25-40
abbrev ExponentialRecursion := @example_4_1_5 -- 192:41-193:10
abbrev SampleFunctionTail := @theorem_4_1_7 -- 193:14-17
abbrev LogarithmOverIndex := @example_4_1_6 -- 193:18-35
abbrev ExponentialAtOne := @example_4_1_7 -- 193:36-78
abbrev GeometricLimits := @example_4_1_8 -- 194:3-42
abbrev ArithmeticOfFiniteLimits := @theorem_4_1_8 -- 194:46-195:53
abbrev GeometricPrefixAndLimit := @example_4_1_11 -- 196:25-43
abbrev FactorialBeatsEveryBase := @example_4_1_12 -- 196:47-197:29
abbrev SequenceCauchyCriterion := @theorem_4_1_13 -- 200:8-40
abbrev DerivativeContraction := @example_4_1_14 -- 200:41-201:48

end Trench.IntroductionToRealAnalysis.Chapter04
