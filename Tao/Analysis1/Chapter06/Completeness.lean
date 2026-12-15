import Tao.Analysis1.Chapter06.Oscillations

noncomputable section
namespace Tao.Analysis1.Chapter06
open Filter Set
open scoped Topology

-- 164:23-23 Pointwise comparison persists through both indexed extrema and both nested extrema.
theorem exercise_6_4_4 (a b : Stream) (h : ∀ i, a i ≤ b i) :
    SeqSup a ≤ SeqSup b ∧ SeqInf a ≤ SeqInf b ∧
    UpperLimit a ≤ UpperLimit b ∧ LowerLimit a ≤ LowerLimit b := by
  have p (i) : lifted a i ≤ lifted b i := EReal.coe_le_coe_iff.mpr (h i)
  exact ⟨iSup_mono p,iInf_mono p,
    iInf_mono (fun N => upperBound fun i hi => (p i).trans (tailUpper hi)),
    iSup_mono (fun N => lowerBound fun i hi => (tailLower hi).trans (p i))⟩
abbrev CompareEveryEnvelope := exercise_6_4_4

-- 162:4-21 The comparison principle for all four extended values.
theorem lemma_6_4_13 (a b : Stream) (h : ∀ i, a i ≤ b i) :
    SeqSup a ≤ SeqSup b ∧ SeqInf a ≤ SeqInf b ∧
    UpperLimit a ≤ UpperLimit b ∧ LowerLimit a ≤ LowerLimit b := CompareEveryEnvelope a b h
abbrev CompareExtrema := lemma_6_4_13

-- 164:24-24 Compare with the lower and upper streams, then identify both limiting extrema.
theorem exercise_6_4_5 (a b c : Stream) (L : ℝ) (h : ∀ n, a n ≤ b n ∧ b n ≤ c n)
    (l : Approaches a L) (u : Approaches c L) : Approaches b L := by
  have low := (CompareExtrema a b (fun i => (h i).1)).2.2.2
  have high := (CompareExtrema b c (fun i => (h i).2)).2.2.1
  rw [((EqualEnvelopes a L).mp l).2] at low
  rw [((EqualEnvelopes c L).mp u).1] at high
  have mid := (EnvelopeOrder b).2.1
  exact (EqualEnvelopes _ _).mpr ⟨le_antisymm high (low.trans mid),le_antisymm (mid.trans high) low⟩
abbrev SqueezeByComparison := exercise_6_4_5

-- 162:22-33 Trapping between streams with common limit gives that limit.
theorem corollary_6_4_14 (a b c : Stream) (L : ℝ) (h : ∀ n, a n ≤ b n ∧ b n ≤ c n)
    (l : Approaches a L) (u : Approaches c L) : Approaches b L := SqueezeByComparison a b c L h l u
abbrev Squeeze := corollary_6_4_14

-- 162:34-37 The two signed multiples of the unit fraction both vanish.
theorem example_6_4_15_bounds : Approaches (fun n => -2 * unitFrac n) 0 ∧
    Approaches (fun n => 2 * unitFrac n) 0 := by
  constructor
  · simpa using theorem_6_1_19_c UnitFractionLimit (-2)
  · simpa using theorem_6_1_19_c UnitFractionLimit 2
abbrev DoubleFractionLimits := example_6_4_15_bounds

-- 162:37-41 A stream trapped between minus and plus two over the positive label tends to zero.
theorem example_6_4_15 (b : Stream) (h : ∀ i, -2*unitFrac i ≤ b i ∧ b i ≤ 2*unitFrac i) :
    Approaches b 0 := Squeeze _ _ _ _ h DoubleFractionLimits.1 DoubleFractionLimits.2
abbrev DoubleFractionTrap := example_6_4_15

-- 162:42-44 The sign starts negative and the correction is the square of the unit fraction.
theorem example_6_4_15_signed : Approaches (fun i => signsOne i * unitFrac i + (unitFrac i)^2) 0 := by
  apply DoubleFractionTrap
  intro i
  have p := fracPos i
  have q : unitFrac i ≤ 1 := (fracDown (Nat.zero_le i)).trans (by simp [unitFrac])
  have b : |signsOne i * unitFrac i| ≤ unitFrac i := by
    simp [signsOne,alternating,abs_mul,abs_pow,abs_of_pos p]
  exact ⟨by nlinarith [(abs_le.mp b).1],by nlinarith [(abs_le.mp b).2]⟩
abbrev PerturbedAlternatingFractions := example_6_4_15_signed

-- 162:44-45 Inductively bound the positive label by its power of two and invert.
theorem example_6_4_15_induction (i : ℕ) : 0 ≤ powers (1/2) i ∧ powers (1/2) i ≤ unitFrac i := by
  have h : (i:ℝ)+1 ≤ 2^(i+1) := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ _ (i+1)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold powers unitFrac
  rw [div_pow,one_pow]
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity) h⟩
abbrev HalfPowerEstimate := example_6_4_15_induction

-- 162:43-45 Apply the sandwich to the negative powers of two.
theorem example_6_4_15_half : Approaches (powers (1/2)) 0 := by
  apply DoubleFractionTrap
  intro i
  obtain ⟨p,q⟩ := HalfPowerEstimate i
  constructor <;> linarith [fracPos i]
abbrev HalfPowersBySqueeze := example_6_4_15_half

-- 164:25-31 Strict inequalities between terms allow equal suprema, as permitted by weak comparison.
theorem exercise_6_4_6 :
    RealBounded ninesR ∧ RealBounded (fun _ => 1) ∧ (∀ i, ninesR i < 1) ∧
    SeqSup ninesR ≤ SeqSup (fun _ => 1) ∧ ¬SeqSup ninesR < SeqSup (fun _ => 1) := by
  have b (i) : ninesR i < 1 := sub_lt_self _ (by positivity)
  have u : SeqSup ninesR = 1 := NinesExtrema.2.1
  have l : SeqSup (fun _ => 1) ≤ 1 := (SequenceUpperProperty _).2.1 _ (fun _ => le_rfl)
  exact ⟨ConvergentMajorant _ ⟨_,NinesLimit⟩,⟨1,one_pos,fun _ => by norm_num⟩,b,
    (CompareExtrema _ _ (fun i => (b i).le)).1,(l.trans u.ge).not_gt⟩
abbrev StrictSupComparisonFails := exercise_6_4_6

-- 164:32-33 The two zero-limit tests have identical error terms.
theorem exercise_6_4_7 (a : Stream) : Approaches a 0 ↔ Approaches (fun n => |a n|) 0 := by
  simp only [WeakLimitCriterion,sub_zero,abs_abs]
abbrev AbsoluteErrorTest := exercise_6_4_7

-- 162:51-163:4 The absolute-value stream tends to zero exactly when the original does.
theorem corollary_6_4_17 (a : Stream) : Approaches a 0 ↔ Approaches (fun n => |a n|) 0 :=
  AbsoluteErrorTest a
abbrev ZeroTest := corollary_6_4_17

-- 164:32-33 For each nonzero replacement a constant stream refutes one direction of the equivalence.
theorem exercise_6_4_7_other (x : ℝ) (h : x ≠ 0) :
    ∃ a : Stream, ¬(Approaches a x ↔ Approaches (fun n => |a n|) x) := by
  rcases lt_or_gt_of_ne h with p|p
  · refine ⟨fun _ => x,fun H => ?_⟩
    have e : |x| = x := tendsto_nhds_unique tendsto_const_nhds (H.mp tendsto_const_nhds)
    linarith [abs_nonneg x]
  · refine ⟨fun _ => -x,fun H => ?_⟩
    have t : Approaches (fun _ => |-x|) x := by rw [abs_neg,abs_of_pos p]; exact tendsto_const_nhds
    have e : -x = x := tendsto_nhds_unique tendsto_const_nhds (H.mpr t)
    linarith
abbrev ZeroIsEssential := exercise_6_4_7_other

-- 163:16-24 Both limiting extrema of a bounded stream are finite.
theorem p163_l16 (a : Stream) (h : RealBounded a) :
    FinitePoint (LowerLimit a) ∧ FinitePoint (UpperLimit a) := by
  obtain ⟨M,_,b⟩ := h
  obtain ⟨l,_,u,_⟩ := FiniteSequenceExtrema a M b
  obtain ⟨p,q,r⟩ := EnvelopeOrder a
  exact ⟨finiteBetween (l.trans p) (q.trans (r.trans u)),finiteBetween (l.trans (p.trans q)) (r.trans u)⟩
abbrev BoundedFiniteLimits := p163_l16

-- 163:25-39 A steady tail traps both limiting extrema within its first term plus or minus epsilon.
theorem p163_l25 (a : Stream) (h : RealCauchy a) (e : ℝ) (he : 0 < e) :
    ∃ N, ((a N-e:ℝ):EReal) ≤ TailInf a N ∧ TailInf a N ≤ LowerLimit a ∧
      LowerLimit a ≤ UpperLimit a ∧ UpperLimit a ≤ TailSup a N ∧ TailSup a N ≤ ((a N+e:ℝ):EReal) := by
  obtain ⟨N,H⟩ := ((WeakPairCriterion _).mp h e he).2
  refine ⟨N,lowerBound ?_,belowSup _ _,(EnvelopeOrder a).2.1,aboveInf _ _,upperBound ?_⟩
  · intro i hi
    exact EReal.coe_le_coe_iff.mpr (show a N-e ≤ a i by linarith [(abs_le.mp (H i hi N le_rfl)).1])
  · intro i hi
    exact EReal.coe_le_coe_iff.mpr (show a i ≤ a N+e by linarith [(abs_le.mp (H i hi N le_rfl)).2])
abbrev SteadyEnvelopeTrap := p163_l25

-- 163:7-43 Completeness follows by testing a third of a hypothetical positive endpoint gap.
theorem theorem_6_4_18 (a : Stream) : RealCauchy a ↔ Converges a := by
  refine ⟨fun h => ?_,ConvergentCauchy a⟩
  obtain ⟨⟨l,L⟩,⟨u,U⟩⟩ := BoundedFiniteLimits a (CauchyMajorant a h)
  have p : l ≤ u := EReal.coe_le_coe_iff.mp (L.le.trans ((EnvelopeOrder a).2.1.trans U.ge))
  have eq : l = u := by
    by_contra b
    have d := p.lt_of_ne b
    obtain ⟨N,r,s,_,t,w⟩ := SteadyEnvelopeTrap a h ((u-l)/3) (by linarith)
    have k := EReal.coe_le_coe_iff.mp ((r.trans s).trans L.ge)
    have j := EReal.coe_le_coe_iff.mp (U.le.trans (t.trans w))
    linarith
  subst u
  exact ⟨l,(EqualEnvelopes a l).mpr ⟨U.symm,L.symm⟩⟩
abbrev RealCompleteness := theorem_6_4_18

-- 163:10-12 Restrict completeness to rational streams and identify the limit using the class.
theorem remark_6_4_19 (a : Chapter05.StreamQ) (h : Chapter05.RationalCauchy a) :
    ∃ x, Approaches (fun n => a n) x ∧ x = Chapter05.FormalLimit (Chapter05.pack a h) := by
  obtain ⟨x,p⟩ := (RealCompleteness _).mp ((RationalCauchyBridge _).mp h)
  exact ⟨x,p,tendsto_nhds_unique p (ClassIsLimit _ h)⟩
abbrev RationalInstance := remark_6_4_19

-- 164:4-7 The sequence criterion gives metric completeness.
theorem remark_6_4_20 : CompleteSpace ℝ :=
  Metric.complete_of_cauchySeq_tendsto fun a => (RealCompleteness a).mp
abbrev CompleteRealSpace := remark_6_4_20

-- 164:7-12 The square-root truncations are rational Cauchy but their only real limit is irrational.
theorem remark_6_4_20_gap :
    CauchySeq Chapter04.LowerDecimal ∧
    Approaches (fun n => Chapter04.LowerDecimal n) (Real.sqrt 2) ∧ Irrational (Real.sqrt 2) ∧
    ¬∃ q : ℚ, Tendsto Chapter04.LowerDecimal atTop (𝓝 q) := by
  refine ⟨(Chapter05.MetricCauchyCriterion _).mp ?_,?_,irrational_sqrt_two,?_⟩
  · intro e p
    obtain ⟨N,H⟩ := Chapter04.DecimalApproximantsCauchy e p
    exact ⟨p,N,fun i hi j hj => (H i j hi hj).2⟩
  · exact (ShiftLimit _ _ 1).mpr Chapter05.TwoOpeningLimits.1
  · rintro ⟨q,hq⟩
    apply Chapter04.NoRationalDecimalLimit
    refine ⟨q,fun e he => ?_⟩
    obtain ⟨N,H⟩ := Metric.tendsto_atTop.mp hq (e:ℝ) (by exact_mod_cast he)
    refine ⟨N,fun n hn => ⟨he,?_⟩⟩
    have h := (H n hn).le
    rw [Rat.dist_eq] at h
    change |Chapter04.LowerDecimal n-q| ≤ e
    exact_mod_cast h
abbrev RationalSpaceGap := remark_6_4_20_gap

-- 164:48-57 Approximate a limit point of limit points in two half-budget steps.
theorem exercise_6_4_10 (a b : Stream) (c : ℝ) (h : ∀ i, LimitPoint a (b i))
    (k : LimitPoint b c) : LimitPoint a c := by
  intro e p
  obtain ⟨i,_,q⟩ := (k _ (half_pos p)).2 0
  refine ⟨p,fun N => ?_⟩
  obtain ⟨n,hn,r⟩ := (h i _ (half_pos p)).2 N
  rw [abs_sub_comm] at q
  exact ⟨n,hn,TwoHalfBudgets _ _ _ _ r q⟩
abbrev LimitPointsClosed := exercise_6_4_10

end Tao.Analysis1.Chapter06
