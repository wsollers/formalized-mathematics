import Trench.IntroductionToRealAnalysis.Chapter04.Series
import Lebl.BasicAnalysis1.Chapter05.IntegralTest
import Bruckner.ElementaryRealAnalysis.Chapter03.EulerConstant
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {x y : ℕ → ℝ} {a b r : ℝ}

-- @217:6-52 IntegralTestOnIntegerRay
abbrev theorem_4_3_10 := @Lebl.BasicAnalysis1.Chapter05.proposition_5_5_13
-- @217:53-79 PowerSeriesOfReciprocals
abbrev example_4_3_7_power := proposition_2_5_17
-- @217:53-79 SingleLogarithmDenominatorThreshold
abbrev example_4_3_7_log := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_2_e
-- @238:49-50 ConvergentProductValue
abbrev p238_l49 := @Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_53
-- @236:65-87 SymmetryOfConvolution
abbrev p236_l65 := swapConv
-- @238:53-85 TwoConditionalFactors
theorem example_4_3_27 :
    let z := fun n => (-1:ℝ)^(n+1)/√(idx n)
    Conditional z ∧ (∀ n, 1 ≤ |Convolution z z n|) ∧ ¬seriesConv (Convolution z z) := by
  intro z
  have e : z = fun i => -halfPower i := by ext n; simp [z,halfPower,pow_succ,neg_div]
  have c : Convolution z z = Convolution halfPower halfPower := by
    ext n; simp [e,Convolution,p104_l38]
  rw [c,e]
  obtain ⟨⟨⟨s,t⟩,h⟩,k⟩ := example_2_6_6
  exact ⟨⟨⟨_,by simpa using scaleOrdered (-1) t⟩,by simpa [absolute] using h⟩,k⟩
-- @238:87-88 OrderedUniquenessExercise
abbrev exercise_4_3_1 := @theorem_4_3_2
-- @238:89-90 OrderedLinearityExercise
abbrev exercise_4_3_2 := @theorem_4_3_3
-- @239:3-18 ZeroInsertion
abbrev exercise_4_3_3_b := @Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_7_8
-- @239:19-24 FixedLengthBlocksVanish
theorem exercise_4_3_4_a (h : seriesConv x) (k : ℕ) :
    Lim (fun n => ∑ i ∈ Finset.range (k+1), x (n+i)) 0 := by
  have t := proposition_2_5_9 h
  simpa using (tendsto_finset_sum (Finset.range (k+1)) fun i _ =>
    t.comp (tendsto_add_atTop_nat i))
-- @239:25-26 VanishingBlocksDoNotSuffice
theorem exercise_4_3_4_b : ¬seriesConv reciprocal ∧
    ∀ k : ℕ, Lim (fun n => ∑ i ∈ Finset.range (k+1), reciprocal (n+i)) 0 := by
  refine ⟨example_2_5_11.2,fun k => ?_⟩
  simpa using (tendsto_finset_sum (Finset.range (k+1)) fun i _ =>
    example_2_1_4.comp (tendsto_add_atTop_nat i))
-- @239:27-28 TailRemainderExercise
abbrev exercise_4_3_5 := @corollary_4_3_7

def SmallRemainder (x : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
  ∃ L, OrderedSum (fun i => x (n+i)) L ∧ |L| < ε
lemma smallOfConv (h : seriesConv x) : SmallRemainder x := by
  obtain ⟨l,t⟩ := h
  exact corollary_4_3_7 t
-- @239:29-32 PowerRemaindersVanish
theorem exercise_4_3_6_a (p : 1 < r) : SmallRemainder (pTerm r) :=
  smallOfConv ((proposition_2_5_17 r).mpr p)
-- @239:33-34 AlternatingHarmonicRemainders
theorem exercise_4_3_6_b : SmallRemainder (fun n => (-1:ℝ)^(n+1)/idx n) := by
  apply smallOfConv
  obtain ⟨s,t⟩ := (example_4_3_19 1).2.1.mpr one_pos
  exact ⟨-1*s,by simpa [Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.alternating,
    Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.index,idx,pow_succ,div_eq_mul_inv,mul_assoc]
    using scaleOrdered (-1) t⟩
-- @239:35-36 InterleavingComparison
theorem exercise_4_3_7 (h : ∀ n, 0 ≤ y n ∧ y n ≤ x n ∧ x n ≤ y (n+1)) :
    seriesConv x ↔ seriesConv y :=
  ⟨(proposition_2_5_16 (fun _ => (h _).1) (fun _ => (h _).2.1)).1,fun t =>
    (proposition_2_5_16 (fun _ => (h _).1.trans (h _).2.1) (fun _ => (h _).2.2)).1
      ((proposition_2_5_6 1).mp t)⟩

open Lebl.BasicAnalysis1.Chapter05 in
-- @239:71-81 PositiveIntegralByUnitCells
theorem exercise_4_3_9 {f : ℝ → ℝ} (u : Ray f a) (p : ∀ z ≥ a, 0 ≤ f z) :
    (∃ L, HasTail f a L) ↔ seriesConv (fun n => area f (a+n) (a+n+1)) := by
  have e : prefixSum (fun n => area f (a+n) (a+n+1)) = fun n : ℕ => area f a (a+n) := by
    ext n
    induction n with
    | zero => simp [prefixSum,(point f a).2]
    | succ n ih =>
      rw [remark_2_5_3,ih,u.split (show a ≤ a+n by simp)
        (show a+n ≤ a+((n+1:ℕ):ℝ) by simp)]
      simp [add_assoc]
  have t := tendsto_atTop_add_const_left atTop a (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [seriesConv,OrderedSum,definition_2_5_1,e]
  constructor
  · rintro ⟨L,_,h⟩; exact ⟨_,h.comp t⟩
  · rintro ⟨L,h⟩
    by_contra k
    exact not_tendsto_nhds_of_tendsto_atTop
      (((proposition_5_5_4_i u p).2 (fun b => k (positiveConverges u p b))).comp t) L h

-- @240:46-60 EulerDecimalBounds
abbrev p240_l46 := Bruckner.ElementaryRealAnalysis.Chapter03.note_58
-- @241:80-84 BoundedPrefixesCounterexample
abbrev exercise_4_3_21_a := Bruckner.ElementaryRealAnalysis.Chapter03.p155_l15
-- @241:88-89 NegativeRatioCounterexample
theorem exercise_4_3_21_c :
    let z := fun n : ℕ => (-1:ℝ)^n*2^n
    (∀ n, z n ≠ 0) ∧ eHigh (fun n => z (n+1)/z n) < 1 ∧ ¬seriesConv z := by
  intro z
  have k (n) : z n ≠ 0 := by unfold z; exact mul_ne_zero (by simp) (by positivity)
  have u (n) : z (n+1)/z n = -2 := by
    rw [div_eq_iff (k n)]; unfold z; rw [pow_succ,pow_succ]; ring
  refine ⟨k,by simp [eHigh,liftSeq,u]; exact EReal.coe_lt_coe_iff.mpr (by norm_num : (-2:ℝ) < 1),?_⟩
  simpa only [z,mul_pow] using (example_2_5_10 (r := -1*2) (.inr (by norm_num)))
-- @241:90-91 SignedRaabeCounterexample
theorem exercise_4_3_21_d :
    let z := fun n : ℕ => (-1:ℝ)^n
    (∀ n, z n ≠ 0) ∧ eHigh (fun n => (n:ℝ)*(z (n+1)/z n-1)) < -1 ∧ ¬seriesConv z := by
  intro z
  refine ⟨fun _ => by simp [z],?_,exercise_4_3_21_a.2⟩
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(z (n+1)/z n-1)) atTop atBot := by
    refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg
      (by norm_num : (-2:ℝ) < 0)).congr' (Eventually.of_forall fun n => ?_)
    unfold z; dsimp only; rw [pow_succ,mul_div_cancel_left₀ _ (by simp)]; ring
  rw [exercise_2_3_14_b.mp h]; simpa using EReal.bot_lt_coe (-1)
-- @241:92-94 EventuallyOneSign
theorem exercise_4_3_22 (h : seriesConv x)
    (p : (∀ᶠ n in atTop, 0 ≤ x n) ∨ (∀ᶠ n in atTop, x n ≤ 0)) : absolute x := by
  rcases p with p|p
  · exact (exercise_4_3_3_a (p.mono fun n e => abs_of_nonneg e)).mpr h
  · obtain ⟨s,t⟩ := h
    exact (exercise_4_3_3_a (p.mono fun n e => abs_of_nonpos e)).mpr
      ⟨_,by simpa using scaleOrdered (-1) t⟩
-- @241:95-99 ArbitrarilyLargeFinalBlocks
theorem exercise_4_3_23 (h : Tendsto (prefixSum x) atTop atTop) (N : ℕ) (J : ℝ) :
    ∃ k : ℕ, 0 < k ∧ J < ∑ i ∈ Finset.Icc N (N+k), x i := by
  obtain ⟨k,p,e⟩ := ((eventually_gt_atTop 0).and
    ((h.comp (show Tendsto (fun k : ℕ => N+(k+1)) atTop atTop from tendsto_atTop_mono (fun i => show i ≤ N+(i+1) by omega) tendsto_id)).eventually
      (eventually_gt_atTop (J+prefixSum x N)))).exists
  refine ⟨k,p,?_⟩
  rw [show Finset.Icc N (N+k) = Finset.Ico N (N+k+1) by ext; simp,Finset.sum_Ico_eq_sub _ (by omega)]
  simpa [prefixSum,lt_sub_iff_add_lt,add_assoc] using e
-- @241:100-101 AbsoluteConvergenceExercise
abbrev exercise_4_3_24 := @theorem_4_3_19
-- @242:54-57 SquareSummableProduct
theorem exercise_4_3_29 (h : seriesConv (fun n => x n^2)) (k : seriesConv (fun n => y n^2)) :
    absolute (x*y) := by
  obtain ⟨s,t⟩ := h
  obtain ⟨l,u⟩ := k
  apply (proposition_2_5_16 (fun _ => abs_nonneg _) _).1 ⟨_,addOrdered t u⟩
  intro n; rw [Pi.mul_apply,abs_le]
  constructor <;> nlinarith [sq_nonneg (x n-y n),sq_nonneg (x n+y n),sq_nonneg (x n)]
-- @242:58-61 DivergentSquaresForceConditional
theorem exercise_4_3_30_a (h : seriesConv x) (k : ¬seriesConv (fun i => x i^2)) :
    Conditional x := by
  refine ⟨h,fun e => k ?_⟩
  have t := (proposition_2_5_9 h).abs
  rw [abs_zero] at t
  apply eventualCompare _ e
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ⟨sq_nonneg _,by nlinarith [sq_abs (x n),abs_nonneg (x n)]⟩
-- @242:62-63 AlternatingInverseRootSquares
theorem exercise_4_3_30_b : Conditional halfPower ∧
    Tendsto (prefixSum (fun i => halfPower i^2)) atTop atTop := by
  refine ⟨example_2_6_6.1,?_⟩
  have e (i : ℕ) : halfPower i^2 = reciprocal i := by
    unfold halfPower; rw [div_pow,← pow_mul,mul_comm i 2,pow_mul]; simp [sq_sqrt (idxPos i).le,reciprocal]
  simp_rw [e]; exact Real.tendsto_sum_range_one_div_nat_succ_atTop

-- @243:36-38 FinitePermutationInvariance
theorem exercise_4_3_35 (σ : Equiv.Perm ℕ) (p : ∀ᶠ n in atTop, σ n = n)
    (t : OrderedSum x a) : OrderedSum (x ∘ σ) a := by
  obtain ⟨N,h⟩ := eventually_atTop.mp p
  refine (show Lim (prefixSum x) a from t).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  refine Finset.sum_bij' (fun i _ => σ i) (fun j _ => σ.symm j) ?_ ?_
    (fun i _ => σ.symm_apply_apply i) (fun j _ => σ.apply_symm_apply j) (fun _ _ => rfl)
  · intro i hi; rw [Finset.mem_range] at *
    by_contra! k; exact hi.not_ge ((σ.injective (h _ (hn.trans k))) ▸ k)
  · intro j hj; rw [Finset.mem_range] at *
    by_contra! k
    have e := h _ (hn.trans k); rw [σ.apply_symm_apply] at e
    exact hj.not_ge (e.symm ▸ k)
-- @243:39-41 FiniteLowerInfiniteUpper
theorem exercise_4_3_36_a (h : OrderedSum x a) (k : ¬absolute x) (b : ℝ) :
    ∃ σ : Equiv.Perm ℕ, Extremes (prefixSum (x ∘ σ)) ⊤ ↑b := by
  obtain ⟨σ,l,u⟩ := theorem_4_3_26 h k b ⊤ le_top; exact ⟨σ,u,l⟩
-- @243:39-41 BothInfiniteDirections
theorem exercise_4_3_36_b (h : OrderedSum x a) (k : ¬absolute x) :
    ∃ σ : Equiv.Perm ℕ, Extremes (prefixSum (x ∘ σ)) ⊤ ⊥ := by
  obtain ⟨σ,l,u⟩ := theorem_4_3_26 h k ⊥ ⊤ le_top; exact ⟨σ,u,l⟩
-- @243:39-41 BothExtremesPositiveInfinity
theorem exercise_4_3_36_c (h : OrderedSum x a) (k : ¬absolute x) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (prefixSum (x ∘ σ)) atTop atTop :=
  (Bruckner.ElementaryRealAnalysis.Chapter03.theorem_3_49 h k).2.1
-- @243:72-97 MertensProductExercise
abbrev exercise_4_3_40 := @mertensLeft
-- @243:90-97 MertensPrefixIdentity
theorem p243_l90 (x y : ℕ → ℝ) (n : ℕ) (B : ℝ) :
    prefixSum (Convolution x y) n-prefixSum x n*B =
      ∑ i ∈ Finset.range n, x i*(prefixSum y (n-i)-B) := by
  rw [p105_l10]; simp [prefixSum,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
-- @244:23-34 DominatedSeriesLimit
theorem exercise_4_3_42 (f : ℕ → ℕ → ℝ) (t : ∀ k, Lim (fun n => f n k) (x k))
    (p : ∀ n k, |f n k| ≤ y k) (s : seriesConv y) :
    ∃ F L, (∀ n, OrderedSum (f n) (F n)) ∧ OrderedSum x L ∧ Lim F L := by
  have b := (nonnegBridge (fun k => (abs_nonneg _).trans (p 0 k))).mp s
  have u (n k : ℕ) : ‖f n k‖ ≤ y k := by simpa using p n k
  have q (k : ℕ) : ‖x k‖ ≤ y k :=
    le_of_tendsto (t k).norm (Eventually.of_forall fun n => u n k)
  exact ⟨fun n => ∑' k, f n k,∑' k, x k,
    fun n => (Summable.of_norm_bounded b (u n)).hasSum.tendsto_sum_nat,
    (Summable.of_norm_bounded b q).hasSum.tendsto_sum_nat,
    tendsto_tsum_of_dominated_convergence (f := f) b t (Eventually.of_forall u)⟩
-- @244:35-38 SaturatingDivergentTerms
theorem exercise_4_3_43 (p : ∀ n, 0 < x n) (h : ¬seriesConv x) :
    Tendsto (prefixSum (fun n => x n/(1+x n))) atTop atTop := by
  apply (p092_l30 (fun n => div_nonneg (p n).le (by have := p n; positivity))).2.2
  rintro ⟨s,t⟩
  apply h
  apply eventualCompare _ ⟨_,scaleOrdered 2 t⟩
  filter_upwards [(proposition_2_5_9 ⟨_,t⟩).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn
  have d := p n
  have q : 0 < 1+x n := by positivity
  rw [← mul_div_assoc,le_div_iff₀ q]
  exact ⟨d.le,by nlinarith [(div_lt_iff₀ q).mp hn]⟩

abbrev IntegralTestOnIntegerRay := @theorem_4_3_10 -- 217:6-52
abbrev PowerSeriesOfReciprocals := @example_4_3_7_power -- 217:53-79
abbrev SingleLogarithmDenominatorThreshold := @example_4_3_7_log -- 217:53-79
abbrev ConvergentProductValue := @p238_l49 -- 238:49-50
abbrev SymmetryOfConvolution := @p236_l65 -- 236:65-87
abbrev TwoConditionalFactors := @example_4_3_27 -- 238:53-85
abbrev OrderedUniquenessExercise := @exercise_4_3_1 -- 238:87-88
abbrev OrderedLinearityExercise := @exercise_4_3_2 -- 238:89-90
abbrev ZeroInsertion := @exercise_4_3_3_b -- 239:3-18
abbrev FixedLengthBlocksVanish := @exercise_4_3_4_a -- 239:19-24
abbrev VanishingBlocksDoNotSuffice := @exercise_4_3_4_b -- 239:25-26
abbrev TailRemainderExercise := @exercise_4_3_5 -- 239:27-28
abbrev PowerRemaindersVanish := @exercise_4_3_6_a -- 239:29-32
abbrev AlternatingHarmonicRemainders := @exercise_4_3_6_b -- 239:33-34
abbrev InterleavingComparison := @exercise_4_3_7 -- 239:35-36
abbrev PositiveIntegralByUnitCells := @exercise_4_3_9 -- 239:71-81
abbrev EulerDecimalBounds := @p240_l46 -- 240:46-60
abbrev BoundedPrefixesCounterexample := @exercise_4_3_21_a -- 241:80-84
abbrev NegativeRatioCounterexample := @exercise_4_3_21_c -- 241:88-89
abbrev SignedRaabeCounterexample := @exercise_4_3_21_d -- 241:90-91
abbrev EventuallyOneSign := @exercise_4_3_22 -- 241:92-94
abbrev ArbitrarilyLargeFinalBlocks := @exercise_4_3_23 -- 241:95-99
abbrev AbsoluteConvergenceExercise := @exercise_4_3_24 -- 241:100-101
abbrev SquareSummableProduct := @exercise_4_3_29 -- 242:54-57
abbrev DivergentSquaresForceConditional := @exercise_4_3_30_a -- 242:58-61
abbrev AlternatingInverseRootSquares := @exercise_4_3_30_b -- 242:62-63
abbrev FinitePermutationInvariance := @exercise_4_3_35 -- 243:36-38
abbrev FiniteLowerInfiniteUpper := @exercise_4_3_36_a -- 243:39-41
abbrev BothInfiniteDirections := @exercise_4_3_36_b -- 243:39-41
abbrev BothExtremesPositiveInfinity := @exercise_4_3_36_c -- 243:39-41
abbrev MertensProductExercise := @exercise_4_3_40 -- 243:72-97
abbrev MertensPrefixIdentity := @p243_l90 -- 243:90-97
abbrev DominatedSeriesLimit := @exercise_4_3_42 -- 244:23-34
abbrev SaturatingDivergentTerms := @exercise_4_3_43 -- 244:35-38

end Trench.IntroductionToRealAnalysis.Chapter04
