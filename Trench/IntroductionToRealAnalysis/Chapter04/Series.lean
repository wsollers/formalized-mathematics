import Trench.IntroductionToRealAnalysis.Chapter04.Subsequences
import Lebl.BasicAnalysis1.Chapter02.Rearrangements
import Lebl.BasicAnalysis1.Chapter02.SeriesExercises
import Lebl.BasicAnalysis1.Chapter02.MoreSeries
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsSigned
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsRoots
import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsLog
import Bruckner.ElementaryRealAnalysis.Chapter03.RearrangementsExercises
import Bruckner.ElementaryRealAnalysis.Chapter03.RearrangementsRiemann
import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProductExercises
import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProductPowers
import Bruckner.ElementaryRealAnalysis.Chapter03.CriteriaSchwarz

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {x y : ℕ → ℝ} {a b r : ℝ}

-- @210:51-211:30 SumInEnumerationOrder
abbrev definition_4_3_1 := OrderedSum
-- @211:3-30 ExtendedSeriesLimit
def p211_l03 (x : ℕ → ℝ) (s : EReal) := Tendsto (liftSeq (prefixSum x)) atTop (𝓝 s)
-- @211:32-62 GeometricConvergenceAndDivergence
theorem example_4_3_1 (r : ℝ) :
    (seriesConv (fun n => r^n) ↔ |r| < 1) ∧
    (|r| < 1 → OrderedSum (fun n => r^n) (1/(1-r))) := by
  have h := fun p : |r| < 1 => proposition_2_5_5 (abs_lt.mp p).1 (abs_lt.mp p).2
  exact ⟨⟨fun t => by
    by_contra k
    exact example_2_5_10 (r := r) (by rw [not_lt,le_abs] at k; exact k.imp_right (by intro e; linarith)) t,
    fun p => ⟨_,h p⟩⟩,h⟩
-- @212:3-23 ZeroExtendedFiniteSum
theorem p212_l03 (n : ℕ) (h : ∀ i ≥ n, x i = 0) : OrderedSum x (prefixSum x n) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact Finset.sum_subset (Finset.range_mono hk) (fun i _ hi => h i (by simpa using hi))
-- @212:26-26 UniqueOrderedSum
theorem theorem_4_3_2 (u : OrderedSum x a) (v : OrderedSum x b) : a = b :=
  tendsto_nhds_unique u v
-- @212:27-54 OrderedSumArithmetic
theorem theorem_4_3_3 (u : OrderedSum x a) (v : OrderedSum y b) (r : ℝ) :
    OrderedSum (fun i => r*x i) (r*a) ∧ OrderedSum (x+y) (a+b) ∧ OrderedSum (x-y) (a-b) :=
  ⟨scaleOrdered r u,addOrdered u v,by unfold OrderedSum definition_2_5_1 prefixSum; simpa [prefixSum,
    Finset.sum_sub_distrib] using! (show Lim (prefixSum x) a from u).sub (show Lim (prefixSum y) b from v)⟩
-- @212:55-213:11 TailAndInitialSum
abbrev p212_l55 := @p089_l24
-- @213:12-19 DroppingAnyFinitePrefix
abbrev lemma_4_3_4 := @proposition_2_5_6
-- @213:39-64 EquivalentStartingIndices
theorem p213_l39 (k j : ℕ) (e : j ≤ k) :
    Tail (fun n => x (n+j)) (k-j) = Tail x k := by
  funext n; change x (n+(k-j)+j) = x (n+k); rw [add_assoc,Nat.sub_add_cancel e]
-- @214:6-24 CauchyBlocks
theorem theorem_4_3_5 : seriesConv x ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ k > n, |∑ i ∈ Finset.Ico n k, x i| < ε :=
  p089_l49.symm.trans proposition_2_5_8
-- @214:25-43 GeometricSeriesViaBlocks
theorem example_4_3_3 (r : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ k > n, |∑ i ∈ Finset.Ico n k, r^i| < ε)
      ↔ |r| < 1 := theorem_4_3_5.symm.trans (example_4_3_1 r).1
-- @214:27-34 ZeroRatioStrictBlockBoundFails
theorem p214_l27_counterexample :
    ¬ |∑ i ∈ Finset.range 1, (0:ℝ)^(1+i)| < |(0:ℝ)|^1/(1-|0|) := by norm_num
-- @214:27-34 GeometricBlockBoundIncludingZero
theorem p214_l27_corrected (h : |r| < 1) (n k : ℕ) :
    |∑ i ∈ Finset.range k, r^(n+1+i)| ≤ |r|^(n+1)/(1-|r|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_pow,pow_add _ (n+1)]
  rw [← Finset.mul_sum,geom_sum_eq h.ne,show |r|^k-1 = -(1-|r|^k) by ring,
    show |r|-1 = -(1-|r|) by ring,neg_div_neg_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))) (sub_nonneg.mpr h.le)
-- @214:44-44 TermsMustVanish
abbrev corollary_4_3_6 := @proposition_2_5_9
-- @215:3-6 VanishingIsNotSufficient
abbrev p215_l03 := example_2_5_11
-- @215:7-23 SmallInfiniteRemainders
abbrev corollary_4_3_7 := @Bruckner.ElementaryRealAnalysis.Chapter03.p156_l39
-- @215:24-57 GeometricRemainder
theorem example_4_3_4 (h : |r| < 1) :
    (∀ m, OrderedSum (fun i => r^(m+i)) (r^m/(1-r))) ∧
    Lim (fun m => r^m/(1-r)) 0 := ⟨p091_l100 h,by
      simpa using ((example_4_1_8 r).1 h).div_const (1-r)⟩
-- @215:63-216:5 NonnegativePartialSums
theorem theorem_4_3_8 (p : ∀ n, 0 ≤ x n) :
    (seriesConv x ↔ BddAbove (range (prefixSum x))) ∧
    (¬seriesConv x → Tendsto (prefixSum x) atTop atTop) ∧
    p211_l03 x (⨆ n, liftSeq (prefixSum x) n) := by
  obtain ⟨m,_,e⟩ := p092_l30 p
  exact ⟨⟨fun h => (p051_l14.mp (proposition_2_1_7 h)).1,fun h =>
    ⟨_,tendsto_atTop_ciSup m h⟩⟩,e,theorem_4_1_6_a m⟩

-- @216:6-8 NonnegativeTailDivergenceIsEscape
theorem p216_l06 (p : ∀ᶠ n in atTop, 0 ≤ x n) (h : ¬seriesConv x) :
    Tendsto (prefixSum x) atTop atTop := by
  obtain ⟨N,t⟩ := eventually_atTop.mp p
  have u := (theorem_4_3_8 (x := Tail x N) fun i => t _ (by omega : N ≤ i+N)).2.1
    (mt (proposition_2_5_6 N).mpr h)
  rw [← tendsto_add_atTop_iff_nat N]
  have e (n) : prefixSum x (n+N) = prefixSum x N + prefixSum (Tail x N) n := by
    unfold prefixSum Tail definition_2_1_14
    rw [add_comm n N,Finset.sum_range_add]; simp [add_comm]
  simp_rw [e]
  exact tendsto_atTop_add_const_left _ _ u

lemma splitEscape (h : r < -1) :
    Tendsto (fun n : ℕ => r^(odds n)) atTop atTop ∧
    Tendsto (fun n : ℕ => r^(evens n)) atTop atBot := by
  have e : Tendsto (fun n : ℕ => r^(odds n)) atTop atTop := by
    simpa only [odds,pow_mul] using
      tendsto_pow_atTop_atTop_of_one_lt (show 1 < r^2 by nlinarith)
  exact ⟨e,by simpa [evens,odds,pow_succ] using
    e.atTop_mul_const_of_neg (show r < 0 by linarith)⟩

-- @211:51-62 GeometricPrefixEscapes
theorem p211_l51 (r : ℝ) :
    (1 ≤ r → Tendsto (prefixSum (fun n => r^n)) atTop atTop) ∧
    (r < -1 → Tendsto (fun m => prefixSum (fun n => r^n) (2*m)) atTop atBot ∧
      Tendsto (fun m => prefixSum (fun n => r^n) (2*m+1)) atTop atTop) := by
  constructor
  · intro p
    exact (theorem_4_3_8 (fun n => pow_nonneg (zero_le_one.trans p) n)).2.1
      (fun t => ((example_4_3_1 r).1.mp t).not_ge (p.trans (le_abs_self r)))
  intro p
  have d : 0 < 1-r := by linarith
  have e (m : ℕ) : prefixSum (fun n => r^n) m = (1 + -r^m)/(1-r) := by
    rw [prefixSum,geom_sum_eq (by linarith : r ≠ 1)]
    rw [show r^m-1 = -(1 + -r^m) by ring, show r-1 = -(1-r) by ring,neg_div_neg_eq]
  simp_rw [e]
  obtain ⟨u,v⟩ := splitEscape p
  exact ⟨(tendsto_atBot_add_const_left atTop 1 (tendsto_neg_atTop_atBot.comp u)).atBot_div_const d,
    (tendsto_atTop_add_const_left atTop 1 (tendsto_neg_atBot_atTop.comp v)).atTop_div_const d⟩
-- @216:9-11 AlternatingUnitPrefixCycle
theorem p216_l09 (m : ℕ) :
    prefixSum (fun n => (-1:ℝ)^n) (2*m) = 0 ∧
    prefixSum (fun n => (-1:ℝ)^n) (2*m+1) = 1 := by
  simp [prefixSum,geom_sum_eq (by norm_num : (-1:ℝ) ≠ 1),pow_succ,pow_mul]
  <;> norm_num

-- @216:12-33 BothDirectComparisons
theorem theorem_4_3_9 (p : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    (seriesConv y → seriesConv x) ∧
    (Tendsto (prefixSum x) atTop atTop → Tendsto (prefixSum y) atTop atTop) :=
  ⟨(proposition_2_5_16 p h).1,fun t => tendsto_atTop_mono
    (fun n => Finset.sum_le_sum (fun i _ => h i)) t⟩

lemma eventualCompare (p : ∀ᶠ i in atTop, 0 ≤ x i ∧ x i ≤ y i) (t : seriesConv y) : seriesConv x := by
  obtain ⟨N,e⟩ := eventually_atTop.mp p
  exact (proposition_2_5_6 N).mpr ((proposition_2_5_16
    (fun i => (e (i+N) (by omega)).1) (fun i => (e (i+N) (by omega)).2)).1
    ((proposition_2_5_6 N).mp t))

-- @216:34-41 GeometricOverIndex
theorem example_4_3_5 (p : 0 < r) (h : r < 1) : seriesConv (fun n => r^n/(n:ℝ)) := by
  apply eventualCompare _ ((example_4_3_1 r).1.mpr (by rwa [abs_of_pos p]))
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨by positivity,div_le_self (by positivity) (by exact_mod_cast hn)⟩
-- @216:34-38 FirstGeometricQuotientIsEqual
theorem p216_l34_counterexample :
    (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 ∧ ¬ ((1:ℝ)/2)^1/1 < (1/2)^1 := by norm_num
-- @216:34-38 StrictGeometricQuotientAfterOne
theorem p216_l34_corrected (p : 0 < r) (n : ℕ) (h : 1 < n) :
    r^n/(n:ℝ) < r^n := div_lt_self (by positivity) (by exact_mod_cast h)
-- @216:42-44 FirstGeometricMultipleIsEqual
theorem p216_l42_counterexample : ¬ ((1:ℝ)^1 < 1*1^1) := by norm_num
-- @216:42-44 StrictGeometricMultipleAfterOne
theorem p216_l42_corrected (p : 0 < r) (n : ℕ) (h : 1 < n) :
    r^n < (n:ℝ)*r^n := lt_mul_of_one_lt_left (by positivity) (by exact_mod_cast h)
-- @216:42-46 IndexTimesGeometricDiverges
theorem example_4_3_6 (p : 1 ≤ r) : ¬seriesConv (fun n => (n:ℝ)*r^n) := by
  intro h
  apply example_2_5_10 (.inl p)
  apply eventualCompare _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : 0 ≤ r := zero_le_one.trans p
  exact ⟨by positivity,le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)⟩

-- @219:5-36 UpperRatioComparison
theorem theorem_4_3_11_a (p : ∀ᶠ i in atTop, 0 ≤ x i ∧ 0 < y i)
    (u : eHigh (x/y) < ⊤) (h : seriesConv y) : seriesConv x := by
  obtain ⟨a,q⟩ := finiteUpper u
  obtain ⟨l,t⟩ := h
  apply eventualCompare _ ⟨_,scaleOrdered a t⟩
  exact p.mono fun n e => ⟨e.1,(div_le_iff₀ e.2).mp (q (mem_range_self n))⟩
-- @219:5-36 LowerRatioComparison
theorem theorem_4_3_11_b (p : ∀ᶠ i in atTop, 0 ≤ x i ∧ 0 < y i)
    (u : 0 < eLow (x/y)) (h : ¬seriesConv y) : ¬seriesConv x := by
  rintro ⟨l,t⟩
  obtain ⟨c,hc,k⟩ := EReal.exists_between_coe_real u
  have d : 0 < c := by exact_mod_cast hc
  apply h
  apply eventualCompare _ ⟨_,scaleOrdered c⁻¹ t⟩
  filter_upwards [p,eventually_lt_of_lt_liminf k] with n q e
  rw [inv_mul_eq_div]
  exact ⟨q.2.le,(le_div_iff₀ d).mpr (by rw [mul_comm]; exact
    ((lt_div_iff₀ q.2).mp (EReal.coe_lt_coe_iff.mp e)).le)⟩
-- @219:70-76 PositiveRatioLimitTest
theorem corollary_4_3_12 (p : ∀ᶠ i in atTop, 0 ≤ x i ∧ 0 < y i)
    (q : 0 < a) (t : Lim (x/y) a) : seriesConv x ↔ seriesConv y := by
  obtain ⟨u,l⟩ := theorem_4_1_12.mp (EReal.tendsto_coe.mpr t)
  exact ⟨fun h => by_contra fun k => theorem_4_3_11_b p
    (by rw [l]; exact_mod_cast q) k h,theorem_4_3_11_a p (by rw [u]; simp)⟩
-- @220:27-52 SuccessiveRatioComparison
theorem theorem_4_3_13 (p : ∀ n, 0 < x n) (q : ∀ n, 0 < y n)
    (e : ∀ᶠ n in atTop, x (n+1)/x n ≤ y (n+1)/y n) :
    (seriesConv y → seriesConv x) ∧ (¬seriesConv x → ¬seriesConv y) :=
  let h := Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_27 p q e
  ⟨h,mt h⟩

-- @238:91-94 FiniteAlterations
theorem exercise_4_3_3_a (h : x =ᶠ[atTop] y) : seriesConv x ↔ seriesConv y := by
  obtain ⟨N,p⟩ := eventually_atTop.mp h
  rw [proposition_2_5_6 N,proposition_2_5_6 (x := y) N,
    show Tail x N = Tail y N from funext fun i => p _ (by omega : N ≤ i+N)]

open Bruckner.ElementaryRealAnalysis.Chapter03 in
-- @220:53-221:51 UpperAndLowerRatioTests
theorem theorem_4_3_14 (p : ∀ᶠ n in atTop, 0 < x n) :
    (eHigh (Advanced.ratio x) < 1 → seriesConv x) ∧
    (1 < eLow (Advanced.ratio x) → Tendsto (prefixSum x) atTop atTop) := by
  let z := fun n => if 0 < x n then x n else 1
  have q (n) : 0 < z n := by unfold z; split <;> positivity
  have e : x =ᶠ[atTop] z := p.mono fun n hn => (if_pos hn).symm
  have t : liftSeq (Advanced.ratio x) =ᶠ[atTop] liftSeq (Advanced.ratio z) := by
    filter_upwards [e,(tendsto_add_atTop_nat 1).eventually e] with n hn hn'
    change (↑(x (n+1)/x n) : EReal) = ↑(z (n+1)/z n)
    rw [hn,hn']
  have k := exercise_4_3_3_a e
  rw [eHigh,eLow,limsup_congr t,liminf_congr t]
  exact ⟨fun h => k.mpr (exercise_3_6_11_a q h),
    fun h => p216_l06 (p.mono fun _ hn => hn.le) (mt k.mp (exercise_3_6_11_b q h).1)⟩
-- @221:39-51 RatioBoundaryInconclusive
abbrev p221_l39 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_11_c
-- @222:4-15 RatioLimitCriterion
theorem corollary_4_3_15 (p : ∀ᶠ n in atTop, 0 < x n) {L : EReal}
    (t : Tendsto (liftSeq (fun n => x (n+1)/x n)) atTop (𝓝 L)) :
    (L < 1 → seriesConv x) ∧ (1 < L → Tendsto (prefixSum x) atTop atTop) := by
  obtain ⟨u,v⟩ := theorem_4_1_12.mp t
  exact ⟨fun h => (theorem_4_3_14 p).1 (u.trans_lt h),
    fun h => (theorem_4_3_14 p).2 (h.trans_eq v.symm)⟩
-- @225:5-30 RootCriterion
theorem theorem_4_3_17 (p : ∀ᶠ n in atTop, 0 ≤ x n) :
    (eHigh (roots x) < 1 → seriesConv x) ∧
    (1 < eHigh (roots x) → Tendsto (prefixSum x) atTop atTop) :=
  ⟨fun h => proposition_2_5_15 (proposition_2_6_1.1 h),
    fun h => p216_l06 p (proposition_2_6_1.2 h)⟩
-- @225:31-53 RootBoundaryInconclusive
abbrev p225_l31 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_12_c
-- @225:78-79 AbsoluteConvergence
abbrev definition_4_3_18 := absolute
-- @226:3-5 NonnegativeAbsoluteEquivalence
theorem example_4_3_17 (p : ∀ n, 0 ≤ x n) : seriesConv x ↔ absolute x :=
  (nonnegBridge p).trans absoluteBridge.symm
-- @226:6-23 SineWithSummablePowers
theorem example_4_3_18 (θ : ℝ) (p : 1 < r) :
    absolute (fun i => sin (idx i*θ)/(idx i)^r) := by
  apply (proposition_2_5_16 (fun _ => abs_nonneg _) _).1 ((proposition_2_5_17 r).mpr p)
  intro i
  have := idxPos i
  rw [abs_div,abs_of_pos (rpow_pos_of_pos this r)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
-- @226:24-37 AlternatingPowerClassification
abbrev example_4_3_19 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_18
-- @227:5-11 AbsoluteImpliesOrdinary
abbrev theorem_4_3_19 := @proposition_2_5_15
-- @227:12-14 ConditionalConvergence
abbrev p227_l12 := Conditional
-- @227:18-228:24 DirichletWithSummableVariation
abbrev theorem_4_3_20 := @exercise_2_5_17
-- @227:36-228:13 DiscretePartsIdentity
abbrev p227_l36 := Bruckner.ElementaryRealAnalysis.Chapter03.p185_l30
-- @229:31-51 DecreasingWeightTest
abbrev corollary_4_3_21 := @Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_44
-- @229:59-230:5 AlternatingSeriesTest
abbrev corollary_4_3_22 := @Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_43

def block (x : ℕ → ℝ) (k : ℕ → ℕ) (i : ℕ) := prefixSum x (k (i+1))-prefixSum x (k i)
lemma blockSum (k : ℕ → ℕ) (h : k 0 = 0) :
    prefixSum (block x k) = prefixSum x ∘ k := by
  ext n
  change (∑ i ∈ Finset.range n, (prefixSum x (k (i+1))-prefixSum x (k i))) = prefixSum x (k n)
  rw [Finset.sum_range_sub (fun i => prefixSum x (k i)),h]; simp [prefixSum]
-- @230:11-32 GroupConsecutiveBlocks
theorem theorem_4_3_23_corrected (k : ℕ → ℕ) (h : k 0 = 0) (m : StrictMono k) {s : EReal}
    (u : p211_l03 x s) : p211_l03 (block x k) s := by
  rw [p211_l03,blockSum _ h]; exact u.comp m.tendsto_atTop

-- @230:11-32 SubsamplingBlocksCanOmitTheWholeMass
theorem theorem_4_3_23_counterexample :
    ∃ u : ℕ → ℝ, OrderedSum u 1 ∧
      OrderedSum (fun j => block u (fun i => 2*i) (2*j+1)) 0 ∧
      ¬OrderedSum (fun j => block u (fun i => 2*i) (2*j+1)) 1 := by
  let u := fun n : ℕ => if n = 0 then (1:ℝ) else 0
  have v (n : ℕ) (p : 0 < n) : prefixSum u n = 1 := by
    rw [prefixSum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr p)]
    · simp [u]
    exact fun i _ h => if_neg h
  have w : OrderedSum (fun j => block u (fun i => 2*i) (2*j+1)) 0 := by
    have z (j : ℕ) : block u (fun i => 2*i) (2*j+1) = 0 := by
      rw [block,v _ (by omega),v _ (by omega),sub_self]
    simpa [prefixSum] using p212_l03 (x := fun j => block u (fun i => 2*i) (2*j+1))
      0 (fun j _ => z j)
  exact ⟨u,(v 1 one_pos) ▸ p212_l03 (x := u) 1 (fun i hi => if_neg (by omega)),w,
    fun t => zero_ne_one (theorem_4_3_2 w t)⟩
-- @230:33-58 AlternatingRemainderBracket
abbrev example_4_3_23 := @Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_43

lemma orderedPairs (t : OrderedSum x a) : OrderedSum (pairs x) a :=
  ((show Lim (prefixSum x) a from t).comp oddsStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun k => (pairSum x k).symm)

-- @230:33-44 SignedRemainderInPairs
theorem p230_l33 (t : OrderedSum (fun n => (-1:ℝ)^n*x n) a) (m : ℕ) :
    OrderedSum (fun j => (-1:ℝ)^m*(x (2*j+m)-x (2*j+m+1)))
      (a-prefixSum (fun n => (-1:ℝ)^n*x n) m) := by
  have h : OrderedSum (Tail (fun n => (-1:ℝ)^n*x n) m)
      (a-prefixSum (fun n => (-1:ℝ)^n*x n) m) := by
    rw [p089_l24]; simpa using t
  convert orderedPairs h using 1
  ext j
  simp only [pairs,Tail,definition_2_1_14,show 2*j+1+m = 2*j+m+1 by omega,
    pow_succ,pow_add,pow_mul]
  norm_num; ring

-- @230:45-57 PairTheRemainderAfterOneExtraTerm
theorem p230_l45_corrected (t : OrderedSum (fun n => (-1:ℝ)^n*x n) a) (k : ℕ) :
    OrderedSum (fun j => (-1:ℝ)^(k+1)*(x (2*j+k+2)-x (2*j+k+3)))
      (prefixSum (fun n => (-1:ℝ)^n*x n) (k+1)+(-1:ℝ)^(k+1)*x (k+1)-a) := by
  convert scaleOrdered (-1) (p230_l33 t (k+2)) using 1
  · ext j
    rw [show 2*j+(k+2) = 2*j+k+2 by omega,show k+2 = k+1+1 by omega,
      pow_succ _ (k+1)]
    ring
  · rw [remark_2_5_3 _ (k+1)]; ring

-- @230:45-57 WrongOffsetInSecondPairing
theorem p230_l45_counterexample :
    ∃ v : ℕ → ℝ, Antitone v ∧ Lim v 0 ∧ OrderedSum (fun n => (-1:ℝ)^n*v n) 0 ∧
      OrderedSum (fun j => v (2*j+2)-v (2*j+1)) (-1) ∧
      v 0-(v 1-(-1)) ≠ 0 := by
  let v := fun i : ℕ => if i < 2 then (1:ℝ) else 0
  refine ⟨v,fun i j e => ?_,?_,?_,?_,by norm_num [v]⟩
  · unfold v; split_ifs <;> norm_num <;> omega
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with i hi
    simp [v,hi.not_gt] <;> omega
  · convert p212_l03 (x := fun n => (-1:ℝ)^n*v n) 2
      (fun i hi => by simp [v,hi.not_gt] <;> omega) using 1
    norm_num [prefixSum,Finset.sum_range_succ,v]
  · convert p212_l03 (x := fun j => v (2*j+2)-v (2*j+1)) 1
      (fun j hj => by simp [v,show ¬2*j+1 < 2 by omega] <;> omega) using 1
    norm_num [prefixSum,v]
-- @231:3-18 GroupingDivergentSeries
theorem example_4_3_24 :
    let z := fun i : ℕ => (-1:ℝ)^i
    ¬seriesConv z ∧ (∀ n, prefixSum z (2*n) = 0) ∧ (∀ n, prefixSum z (2*n+1) = 1) := by
  intro z
  have e (n) : prefixSum z (2*n) = 0 := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,remark_2_5_3,remark_2_5_3,ih]
      simp [z,pow_succ]
  exact ⟨example_2_5_10 (.inr le_rfl),e,fun n => by
    rw [remark_2_5_3,e]; simp [z,pow_mul]⟩
-- @231:21-28 RearrangeByPermutation
abbrev p231_l21 := Rearrange
-- @231:29-232:15 AbsoluteReordering
abbrev theorem_4_3_24 := @proposition_2_6_3
-- @232:17-36 BothSignMassesEscape
theorem theorem_4_3_25 (h : Conditional x) :
    Tendsto (prefixSum (fun n => max (x n) 0)) atTop atTop ∧
    Tendsto (prefixSum (fun n => min (x n) 0)) atTop atBot := by
  obtain ⟨⟨l,t⟩,k⟩ := h
  obtain ⟨p,q,_⟩ := Bruckner.ElementaryRealAnalysis.Chapter03.p198_l27 t k
  have g := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => le_max_right (-x n) 0)).mp q
  refine ⟨(not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => le_max_right (x n) 0)).mp p,?_⟩
  have e (y : ℝ) : -max (-y) 0 = min y 0 := by
    rcases le_total y 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),min_eq_left h,neg_neg]
    · rw [max_eq_right (neg_nonpos.mpr h),min_eq_right h,neg_zero]
  simpa only [prefixSum,Function.comp_def,← Finset.sum_neg_distrib,e] using
    tendsto_neg_atTop_atBot.comp g
-- @232:37-233:61 PrescribeBothExtendedExtremes
abbrev theorem_4_3_26 := @Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_7_14
-- @233:63-234:5 FiniteRectangleProduct
theorem p233_l63 (x y : ℕ → ℝ) (n m : ℕ) :
    prefixSum x n * prefixSum y m = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, x i*y j := by
  unfold prefixSum; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
-- @234:6-235:58 EnumeratingProducts
def p234_l31 (x y : ℕ → ℝ) (e : ℕ ≃ ℕ × ℕ) (i : ℕ) := x (e i).1*y (e i).2
-- @236:44-64 DiagonalProduct
abbrev definition_4_3_28 := Convolution
-- @237:3-31 AbsoluteDiagonalSeriesProduct
theorem theorem_4_3_29 (p : absolute x) (q : absolute y) (t : OrderedSum x a) (u : OrderedSum y b) :
    absolute (Convolution x y) ∧ OrderedSum (Convolution x y) (a*b) :=
  ⟨exercise_2_6_2 p q,theorem_2_6_5 t u (.inl p)⟩
-- @237:32-62 GeometricSquare
abbrev example_4_3_25 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_8_2_corrected
-- @237:63-238:20 ExponentialSeriesCoefficients
abbrev example_4_3_26 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_8_4_coefficients
-- @238:21-40 ExponentialAdditionFromProducts
abbrev p238_l21 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_8_4
-- @238:41-45 ExponentialAdditionLaw
abbrev p238_l41 := @Real.exp_add
-- @238:46-49 OneAbsoluteFactorSufficesForConvolution
abbrev p238_l46 := @theorem_2_6_5

abbrev SumInEnumerationOrder := @definition_4_3_1 -- 210:51-211:30
abbrev ExtendedSeriesLimit := @p211_l03 -- 211:3-30
abbrev GeometricConvergenceAndDivergence := @example_4_3_1 -- 211:32-62
abbrev ZeroExtendedFiniteSum := @p212_l03 -- 212:3-23
abbrev UniqueOrderedSum := @theorem_4_3_2 -- 212:26-26
abbrev OrderedSumArithmetic := @theorem_4_3_3 -- 212:27-54
abbrev TailAndInitialSum := @p212_l55 -- 212:55-213:11
abbrev DroppingAnyFinitePrefix := @lemma_4_3_4 -- 213:12-19
abbrev EquivalentStartingIndices := @p213_l39 -- 213:39-64
abbrev CauchyBlocks := @theorem_4_3_5 -- 214:6-24
abbrev GeometricSeriesViaBlocks := @example_4_3_3 -- 214:25-43
abbrev ZeroRatioStrictBlockBoundFails := @p214_l27_counterexample -- 214:27-34
abbrev GeometricBlockBoundIncludingZero := @p214_l27_corrected -- 214:27-34
abbrev TermsMustVanish := @corollary_4_3_6 -- 214:44-44
abbrev VanishingIsNotSufficient := @p215_l03 -- 215:3-6
abbrev SmallInfiniteRemainders := @corollary_4_3_7 -- 215:7-23
abbrev GeometricRemainder := @example_4_3_4 -- 215:24-57
abbrev NonnegativePartialSums := @theorem_4_3_8 -- 215:63-216:5
abbrev NonnegativeTailDivergenceIsEscape := @p216_l06 -- 216:6-8
abbrev GeometricPrefixEscapes := @p211_l51 -- 211:51-62
abbrev AlternatingUnitPrefixCycle := @p216_l09 -- 216:9-11
abbrev BothDirectComparisons := @theorem_4_3_9 -- 216:12-33
abbrev GeometricOverIndex := @example_4_3_5 -- 216:34-41
abbrev FirstGeometricQuotientIsEqual := @p216_l34_counterexample -- 216:34-38
abbrev StrictGeometricQuotientAfterOne := @p216_l34_corrected -- 216:34-38
abbrev FirstGeometricMultipleIsEqual := @p216_l42_counterexample -- 216:42-44
abbrev StrictGeometricMultipleAfterOne := @p216_l42_corrected -- 216:42-44
abbrev IndexTimesGeometricDiverges := @example_4_3_6 -- 216:42-46
abbrev UpperRatioComparison := @theorem_4_3_11_a -- 219:5-36
abbrev LowerRatioComparison := @theorem_4_3_11_b -- 219:5-36
abbrev PositiveRatioLimitTest := @corollary_4_3_12 -- 219:70-76
abbrev SuccessiveRatioComparison := @theorem_4_3_13 -- 220:27-52
abbrev FiniteAlterations := @exercise_4_3_3_a -- 238:91-94
abbrev UpperAndLowerRatioTests := @theorem_4_3_14 -- 220:53-221:51
abbrev RatioBoundaryInconclusive := @p221_l39 -- 221:39-51
abbrev RatioLimitCriterion := @corollary_4_3_15 -- 222:4-15
abbrev RootCriterion := @theorem_4_3_17 -- 225:5-30
abbrev RootBoundaryInconclusive := @p225_l31 -- 225:31-53
abbrev AbsoluteConvergence := @definition_4_3_18 -- 225:78-79
abbrev NonnegativeAbsoluteEquivalence := @example_4_3_17 -- 226:3-5
abbrev SineWithSummablePowers := @example_4_3_18 -- 226:6-23
abbrev AlternatingPowerClassification := @example_4_3_19 -- 226:24-37
abbrev AbsoluteImpliesOrdinary := @theorem_4_3_19 -- 227:5-11
abbrev ConditionalConvergence := @p227_l12 -- 227:12-14
abbrev DirichletWithSummableVariation := @theorem_4_3_20 -- 227:18-228:24
abbrev DiscretePartsIdentity := @p227_l36 -- 227:36-228:13
abbrev DecreasingWeightTest := @corollary_4_3_21 -- 229:31-51
abbrev AlternatingSeriesTest := @corollary_4_3_22 -- 229:59-230:5
abbrev GroupConsecutiveBlocks := @theorem_4_3_23_corrected -- 230:11-32
abbrev SubsamplingBlocksCanOmitTheWholeMass := @theorem_4_3_23_counterexample -- 230:11-32
abbrev AlternatingRemainderBracket := @example_4_3_23 -- 230:33-58
abbrev SignedRemainderInPairs := @p230_l33 -- 230:33-44
abbrev PairTheRemainderAfterOneExtraTerm := @p230_l45_corrected -- 230:45-57
abbrev WrongOffsetInSecondPairing := @p230_l45_counterexample -- 230:45-57
abbrev GroupingDivergentSeries := @example_4_3_24 -- 231:3-18
abbrev RearrangeByPermutation := @p231_l21 -- 231:21-28
abbrev AbsoluteReordering := @theorem_4_3_24 -- 231:29-232:15
abbrev BothSignMassesEscape := @theorem_4_3_25 -- 232:17-36
abbrev PrescribeBothExtendedExtremes := @theorem_4_3_26 -- 232:37-233:61
abbrev FiniteRectangleProduct := @p233_l63 -- 233:63-234:5
abbrev EnumeratingProducts := @p234_l31 -- 234:6-235:58
abbrev DiagonalProduct := @definition_4_3_28 -- 236:44-64
abbrev AbsoluteDiagonalSeriesProduct := @theorem_4_3_29 -- 237:3-31
abbrev GeometricSquare := @example_4_3_25 -- 237:32-62
abbrev ExponentialSeriesCoefficients := @example_4_3_26 -- 237:63-238:20
abbrev ExponentialAdditionFromProducts := @p238_l21 -- 238:21-40
abbrev ExponentialAdditionLaw := @p238_l41 -- 238:41-45
abbrev OneAbsoluteFactorSufficesForConvolution := @p238_l46 -- 238:46-49

end Trench.IntroductionToRealAnalysis.Chapter04
