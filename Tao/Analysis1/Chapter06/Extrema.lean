import Tao.Analysis1.Chapter06.Extended
import Tao.Analysis1.Chapter01.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace Tao.Analysis1.Chapter06
open Filter Set
open scoped Topology

-- 154:8-14 Take the extended supremum and infimum over all sequence values.
def definition_6_3_1_sup (a : Stream) := sSup (range (lifted a))
abbrev SeqSup := definition_6_3_1_sup

-- 154:8-14 Infimum uses the very same range as supremum.
def definition_6_3_1_inf (a : Stream) := sInf (range (lifted a))
abbrev SeqInf := definition_6_3_1_inf

-- 154:15-18 Indexed extrema compute the corresponding range extrema.
theorem remark_6_3_2 (a : Stream) :
    SeqSup a = (⨆ n, lifted a n) ∧ SeqInf a = (⨅ n, lifted a n) := ⟨rfl,rfl⟩
abbrev IndexedExtrema := remark_6_3_2

-- 156:23-23 The upper bound and leastness clauses follow by applying the set theorem to the range.
theorem exercise_6_3_2_hint (a : Stream) : IsLUB (range (lifted a)) (SeqSup a) :=
  (UniversalExtendedExtrema _).1
abbrev RangeUpperProperty := exercise_6_3_2_hint

-- 156:23-23 A failed strict approximation would itself supply a smaller upper bound.
theorem exercise_6_3_2 (a : Stream) :
    (∀ n, lifted a n ≤ SeqSup a) ∧ (∀ M, (∀ n, lifted a n ≤ M) → SeqSup a ≤ M) ∧
    ∀ y < SeqSup a, ∃ n, y < lifted a n ∧ lifted a n ≤ SeqSup a := by
  have B := RangeUpperProperty a
  have u (i) := B.1 (mem_range_self i)
  have l (M) (h : ∀ i, lifted a i ≤ M) : SeqSup a ≤ M := by
    refine B.2 ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  refine ⟨u,l,fun y hy => ?_⟩
  by_contra h
  exact hy.not_ge (l y fun i => le_of_not_gt fun p => h ⟨i,p,u i⟩)
abbrev ApproximateUpper := exercise_6_3_2

-- 154:57-155:6 Every smaller extended value is exceeded by a term no larger than the supremum.
theorem proposition_6_3_6 (a : Stream) :
    (∀ n, lifted a n ≤ SeqSup a) ∧ (∀ M, (∀ n, lifted a n ≤ M) → SeqSup a ≤ M) ∧
    ∀ y < SeqSup a, ∃ n, y < lifted a n ∧ lifted a n ≤ SeqSup a := ApproximateUpper a
abbrev SequenceUpperProperty := proposition_6_3_6

-- 155:7-9 The dual includes approximation by a term from above.
theorem remark_6_3_7 (a : Stream) :
    (∀ n, SeqInf a ≤ lifted a n) ∧ (∀ M, (∀ n, M ≤ lifted a n) → M ≤ SeqInf a) ∧
    ∀ y > SeqInf a, ∃ n, SeqInf a ≤ lifted a n ∧ lifted a n < y := by
  simp only [(IndexedExtrema a).2]
  refine ⟨fun n => iInf_le _ n,fun _ h => le_iInf h,fun y hy => ?_⟩
  obtain ⟨n,h⟩ := iInf_lt_iff.mp hy
  exact ⟨n,iInf_le _ n,h⟩
abbrev SequenceLowerProperty := remark_6_3_7

theorem finiteBetween {x : EReal} {p q : ℝ} (l : (p:EReal) ≤ x) (u : x ≤ (q:EReal)) :
    FinitePoint x :=
  ⟨_,EReal.coe_toReal (u.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le l).ne'⟩

-- 154:49-56 A two-sided finite bound traps both extrema in the same real interval.
theorem p154_l49 (a : Stream) (M : ℝ) (h : Majorized a M) :
    ((-M:ℝ):EReal) ≤ SeqInf a ∧ SeqInf a ≤ SeqSup a ∧ SeqSup a ≤ (M:EReal) ∧
    FinitePoint (SeqInf a) ∧ FinitePoint (SeqSup a) := by
  have l := (SequenceLowerProperty a).2.1 ((-M:ℝ):EReal)
    (fun i => EReal.coe_le_coe_iff.mpr (abs_le.mp (h i)).1)
  have u := (SequenceUpperProperty a).2.1 (M:EReal)
    (fun i => EReal.coe_le_coe_iff.mpr (abs_le.mp (h i)).2)
  have b := ((SequenceLowerProperty a).1 0).trans ((SequenceUpperProperty a).1 0)
  exact ⟨l,b,u,finiteBetween l (b.trans u),finiteBetween (l.trans b) u⟩
abbrev FiniteSequenceExtrema := p154_l49

def signsOne (i : ℕ) := alternating (i+1)

theorem parityCases (n : ℕ) : (∃ k, n = 2*k) ∨ ∃ k, n = 2*k+1 := by
  by_cases h : n % 2 = 0
  · exact .inl ⟨n/2,by omega⟩
  · exact .inr ⟨n/2,by omega⟩

-- 154:19-26 Starting the sign powers at one gives precisely the two signs, both attained.
theorem example_6_3_3 :
    range signsOne = {(-1:ℝ),1} ∧ SeqSup signsOne = 1 ∧ SeqInf signsOne = -1 := by
  have R : range signsOne = {(-1:ℝ),1} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rcases parityCases i with ⟨k,rfl⟩|⟨k,rfl⟩ <;>
        norm_num [signsOne,alternating,pow_succ,pow_mul]
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨0,by norm_num [signsOne,alternating]⟩
      · exact ⟨1,by norm_num [signsOne,alternating]⟩
  have B (i) : (-1:ℝ) ≤ signsOne i ∧ signsOne i ≤ 1 := by
    have hi : signsOne i ∈ ({-1,1}:Set ℝ) := by rw [← R]; exact mem_range_self i
    simp at hi
    rcases hi with h|h <;> norm_num [h]
  refine ⟨R,le_antisymm ((SequenceUpperProperty _).2.1 _ (fun i =>
    EReal.coe_le_coe_iff.mpr (B i).2)) ?_,le_antisymm ?_ ((SequenceLowerProperty _).2.1 _
      (fun i => EReal.coe_le_coe_iff.mpr (B i).1))⟩
  · simpa [lifted,signsOne,alternating] using (SequenceUpperProperty signsOne).1 1
  · simpa [lifted,signsOne,alternating] using (SequenceLowerProperty signsOne).1 0
abbrev SignRangeExtrema := example_6_3_3

-- 156:22-22 The unit fractions attain their upper endpoint and converge to their lower endpoint.
theorem exercise_6_3_1 : SeqSup unitFrac = 1 ∧ SeqInf unitFrac = 0 := by
  refine ⟨le_antisymm ((SequenceUpperProperty _).2.1 _ ?_) ?_,
    le_antisymm ?_ ((SequenceLowerProperty _).2.1 _ ?_)⟩
  · intro i
    exact EReal.coe_le_coe_iff.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (show (1:ℝ) ≤ i + (1:ℝ) by simp) |>.trans (by norm_num))
  · simpa [lifted,unitFrac] using (SequenceUpperProperty unitFrac).1 0
  · exact ge_of_tendsto (EReal.tendsto_coe.mpr UnitFractionLimit)
      (Eventually.of_forall (SequenceLowerProperty unitFrac).1)
  · exact fun i => EReal.coe_le_coe_iff.mpr (show 0 ≤ unitFrac i by unfold unitFrac; positivity)
abbrev UnitFractionExtrema := exercise_6_3_1

-- 154:27-42 The countable reciprocal range misses zero despite eventual arbitrary proximity.
theorem example_6_3_4 : (range unitFrac).Countable ∧ SeqSup unitFrac = 1 ∧ SeqInf unitFrac = 0 ∧
    0 ∉ range unitFrac ∧ Approaches unitFrac 0 := by
  refine ⟨countable_range _,UnitFractionExtrema.1,UnitFractionExtrema.2,?_,UnitFractionLimit⟩
  rintro ⟨n,h⟩
  exact (show 0 < unitFrac n by unfold unitFrac; positivity).ne' h
abbrev UnattainedLowerEndpoint := example_6_3_4

-- 154:43-48 Counts have infinite supremum and initial infimum.
theorem example_6_3_5 : SeqSup count = ⊤ ∧ SeqInf count = 1 := ⟨CountExtrema.2,CountExtrema.1⟩
abbrev SequenceCountExtrema := example_6_3_5

-- 154:49-50 The negated counts have negative infinite infimum.
theorem p154_l49_bottom : SeqInf (fun n => -count n) = ⊥ :=
  bot_unique (ge_of_tendsto OppositeEscapes.2.1
    (Eventually.of_forall (SequenceLowerProperty _).1))
abbrev NegativeCountInfimum := p154_l49_bottom

-- 155:13-16 Boundedness does not imply Cauchyness or convergence.
theorem p155_l14 : RealBounded alternating ∧ ¬RealCauchy alternating ∧ Diverges alternating :=
  ⟨⟨1,one_pos,fun i => by simp [alternating,abs_pow]⟩,OscillationObstruction.2⟩
abbrev BoundedOscillation := p155_l14

-- 156:25-29 A term above the lower epsilon threshold keeps every subsequent term in the interval.
theorem exercise_6_3_3_hint (a : Stream) (h : Monotone a) (x : ℝ) (hx : SeqSup a = x)
    (e : ℝ) (he : 0 < e) : ∃ N, ∀ n ≥ N, |a n-x| ≤ e := by
  have p : ((x-e:ℝ):EReal) < SeqSup a := by rw [hx]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨N,H,_⟩ := (SequenceUpperProperty a).2.2 _ p
  refine ⟨N,fun n hn => ?_⟩
  have b := (SequenceUpperProperty a).1 n
  rw [hx] at b
  have lo : x-e < a N := EReal.coe_lt_coe_iff.mp H
  have hi : a n ≤ x := EReal.coe_le_coe_iff.mp b
  exact abs_le.mpr ⟨by linarith [h hn],by linarith⟩
abbrev TrapBelowSup := exercise_6_3_3_hint

-- 156:24-29 A finite upper bound ensures a finite supremum; consecutive weak increases suffice.
theorem exercise_6_3_3 (a : Stream) (M : ℝ) (b : ∀ n, a n ≤ M) (h : ∀ n, a n ≤ a (n+1)) :
    ∃ x : ℝ, Approaches a x ∧ SeqSup a = x ∧ x ≤ M := by
  have u := (SequenceUpperProperty a).2.1 (M:EReal) (fun n => EReal.coe_le_coe_iff.mpr (b n))
  obtain ⟨x,hx⟩ := finiteBetween (p := a 0) ((SequenceUpperProperty a).1 0) u
  exact ⟨x,(WeakLimitCriterion _ _).mpr (TrapBelowSup a (monotone_nat_of_le_succ h) x hx.symm),
    hx.symm,EReal.coe_le_coe_iff.mp (hx.le.trans u)⟩
abbrev UpperConvergenceProof := exercise_6_3_3

-- 155:18-29 A nondecreasing sequence with finite upper bound converges to its supremum.
theorem proposition_6_3_8 (a : Stream) (M : ℝ) (b : ∀ n, a n ≤ M) (h : ∀ n, a n ≤ a (n+1)) :
    ∃ x : ℝ, Approaches a x ∧ SeqSup a = x ∧ x ≤ M := UpperConvergenceProof a M b h
abbrev IncreasingLimit := proposition_6_3_8

-- 155:30-33 A nonincreasing sequence with finite lower bound converges to its infimum.
theorem p155_l30 (a : Stream) (M : ℝ) (b : ∀ n, M ≤ a n) (h : ∀ n, a (n+1) ≤ a n) :
    ∃ x : ℝ, Approaches a x ∧ SeqInf a = x ∧ M ≤ x := by
  have l := (SequenceLowerProperty a).2.1 (M:EReal) (fun n => EReal.coe_le_coe_iff.mpr (b n))
  obtain ⟨x,hx⟩ := finiteBetween (q := a 0) l ((SequenceLowerProperty a).1 0)
  have anti : Antitone (lifted a) :=
    fun _ _ p => EReal.coe_le_coe_iff.mpr (antitone_nat_of_succ_le h p)
  refine ⟨x,EReal.tendsto_coe.mp (tendsto_atTop_isGLB anti ?_),hx.symm,
    EReal.coe_le_coe_iff.mp (l.trans hx.ge)⟩
  rw [hx]
  exact isGLB_sInf _
abbrev DecreasingLimit := p155_l30

-- 155:34-35 Monotonicity allows either weak direction.
def p155_l34 (a : Stream) := Monotone a ∨ Antitone a
abbrev EitherDirection := p155_l34

-- 155:36-37 For monotone sequences convergence and boundedness are equivalent.
theorem p155_l36 (a : Stream) (h : EitherDirection a) : Converges a ↔ RealBounded a := by
  refine ⟨ConvergentMajorant _,?_⟩
  rintro ⟨M,_,b⟩
  rcases h with h|h
  · obtain ⟨x,p,_⟩ := IncreasingLimit a M (fun i => (abs_le.mp (b i)).2)
      (fun i => h (Nat.le_succ i))
    exact ⟨x,p⟩
  · obtain ⟨x,p,_⟩ := DecreasingLimit a (-M) (fun i => (abs_le.mp (b i)).1)
      (fun i => h (Nat.le_succ i))
    exact ⟨x,p⟩
abbrev MonotoneConvergenceIff := p155_l36

def piDigits (n : ℕ) : ℝ := ⌊Real.pi * 10^n⌋ / (10:ℝ)^n

-- 155:38-40 Decimal floors of pi start with the indicated five terms.
theorem example_6_3_9_digits : piDigits 0 = 3 ∧ piDigits 1 = 3.1 ∧ piDigits 2 = 3.14 ∧
    piDigits 3 = 3.141 ∧ piDigits 4 = 3.1415 := by
  have p := Real.pi_gt_d4
  have q := Real.pi_lt_d4
  norm_num at p q
  have h (n : ℕ) (z : ℤ) (b : (z:ℝ) ≤ Real.pi*10^n ∧ Real.pi*10^n < (z:ℝ)+1) :
      piDigits n = (z:ℝ)/10^n := by unfold piDigits; rw [Int.floor_eq_iff.mpr b]
  rw [h 0 3, h 1 31, h 2 314, h 3 3141, h 4 31415] <;>
    norm_num <;> try constructor
  all_goals linarith
abbrev FirstPiDigits := example_6_3_9_digits

-- 155:38-40 Decimal refinement is nondecreasing and bounded by four, so its limit is at most four.
theorem example_6_3_9 : Monotone piDigits ∧ (∀ n, piDigits n ≤ 4) ∧
    ∃ x, Approaches piDigits x ∧ x ≤ 4 := by
  have u (n) : piDigits n ≤ 4 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 10^n)).mpr
    exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right
      (show Real.pi ≤ 4 by linarith [Real.pi_lt_d4]) (by positivity))
  have h (n) : piDigits n ≤ piDigits (n+1) := by
    have g : ⌊Real.pi*10^n⌋ * 10 ≤ ⌊Real.pi*10^(n+1)⌋ := by
      apply Int.le_floor.mpr
      push_cast
      rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by norm_num)
    unfold piDigits
    apply (le_div_iff₀ (by positivity)).mpr
    rw [show (10:ℝ)^(n+1) = 10^n*10 by rw [pow_succ],← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    rw [← pow_succ]
    exact_mod_cast g
  obtain ⟨x,p,_,q⟩ := IncreasingLimit _ _ u h
  exact ⟨monotone_nat_of_le_succ h,u,x,p,q⟩
abbrev BoundedPiDigits := example_6_3_9

-- 155:41-43 Without the bound in Proposition 6.3.8 the increasing positive counts are a counterexample.
theorem p155_l41_counterexample : StrictMono count ∧ ¬RealBounded count ∧ Diverges count := by
  refine ⟨fun i j h => ?_,CountsDiverge⟩
  unfold count
  gcongr
abbrev MonotoneAloneInsufficient := p155_l41_counterexample

def powers (x : ℝ) (i : ℕ) := x^(i+1)

-- 156:4-10 Positive powers below one decrease and are bounded below by zero.
theorem p156_l04 (x : ℝ) (p : 0 < x) (q : x < 1) :
    (∀ i, powers x (i+1) < powers x i) ∧ ∀ i, 0 < powers x i := by
  refine ⟨fun i => ?_,fun i => pow_pos p _⟩
  unfold powers
  rw [pow_succ _ (i+1)]
  exact mul_lt_of_lt_one_right (pow_pos p _) q
abbrev DecreasingPositivePowers := p156_l04

-- 155:45-156:19 First obtain a genuine limit, then solve its shift equation.
theorem proposition_6_3_10 (x : ℝ) (p : 0 < x) (q : x < 1) : Approaches (powers x) 0 := by
  obtain ⟨d,b⟩ := DecreasingPositivePowers x p q
  obtain ⟨L,h,_⟩ := DecreasingLimit _ 0 (fun n => (b n).le) (fun n => (d n).le)
  have h' : Approaches (fun n : ℕ => x^n) L := (ShiftLimit _ _ 1).mpr h
  have z : L = 0 := (Chapter01.PowerLimitFixedPoint _ _ h').2.resolve_left q.ne
  exact z ▸ h
abbrev GeometricLimit := proposition_6_3_10

-- 156:32-33 Multiplication of reciprocal and direct powers gives the constant one at every index.
theorem exercise_6_3_4_hint (x : ℝ) (h : 1 < x) (i : ℕ) : powers (1/x) i * powers x i = 1 := by
  unfold powers
  rw [← mul_pow,one_div,inv_mul_cancel₀ (by linarith : x ≠ 0),one_pow]
abbrev ReciprocalProduct := exercise_6_3_4_hint

-- 156:30-35 Above one a presumed finite limit contradicts the constant product limit.
theorem exercise_6_3_4 (x : ℝ) (h : 1 < x) : Diverges (powers x) := by
  rintro ⟨L,H⟩
  have p := GeometricLimit (1/x) (by positivity) ((div_lt_one (by linarith : 0 < x)).mpr h)
  have u := theorem_6_1_19_b p H
  simp only [ReciprocalProduct x h,zero_mul] at u
  exact zero_ne_one (tendsto_nhds_unique u tendsto_const_nhds)
abbrev GrowingPowersDiverge := exercise_6_3_4

-- 156:34-35 The earlier fixed-point calculation needs existence and cannot cancel a zero limit.
theorem exercise_6_3_4_flaws : Diverges (powers 2) ∧
    Approaches (powers (1/2)) 0 ∧ (1/2:ℝ)*0 = 0 ∧ (1/2:ℝ) ≠ 1 :=
  ⟨GrowingPowersDiverge _ (by norm_num),GeometricLimit _ (by norm_num) (by norm_num),
    mul_zero _,by norm_num⟩
abbrev PowerArgumentFailures := exercise_6_3_4_flaws

end Tao.Analysis1.Chapter06
