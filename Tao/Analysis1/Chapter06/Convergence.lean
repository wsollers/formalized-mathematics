import Tao.Analysis1.Chapter05.Bridges
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Push

/-! §6.1. Offset zero is the first allowed integer label, not a discarded term. -/

noncomputable section
namespace Tao.Analysis1.Chapter06
open Chapter04 Chapter05 Filter
open scoped Topology

-- 143:19-20 Distance on the real line is the absolute difference.
abbrev definition_6_1_1 := @dist ℝ _
abbrev LineDistance := definition_6_1_1

-- 143:21-22 Embedding the rational distance gives real distance.
theorem p143_l21 (x y : ℚ) : LineDistance x y = (RationalDistance x y : ℝ) := by
  change dist (x : ℝ) (y : ℝ) = ((|x-y| : ℚ) : ℝ)
  rw [Chapter05.RealDistance, Rat.cast_abs, Rat.cast_sub]
abbrev CastDistance := p143_l21

-- 143:22-24 All seven absolute value and distance conclusions of Proposition 4.3.3 hold over the reals.
theorem p143_l22 (x y z : ℝ) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0)) ∧ |x+y| ≤ |x| + |y| ∧
    (((-y ≤ x ∧ x ≤ y) ↔ |x| ≤ y) ∧ (-|x| ≤ x ∧ x ≤ |x|)) ∧
    (|x*y| = |x| * |y| ∧ |-x| = |x|) ∧
    (0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y)) ∧ dist x y = dist y x ∧
    dist x z ≤ dist x y + dist y z := by
  obtain ⟨p,q,r,s,t,u⟩ := RealAbsoluteLaws x y
  obtain ⟨a,b,c,d⟩ := RealDistanceLaws x y z
  exact ⟨p,q,⟨r,s⟩,⟨t,u⟩,⟨a,b⟩,c,d⟩
abbrev RealMetricLaws := p143_l22

-- 143:25-26 Positive real budgets include equality at the boundary.
abbrev definition_6_1_2 := Chapter05.RealClose
abbrev LineClose := definition_6_1_2

-- 143:25-26 The reversed arguments in the metric formula give the same relation.
theorem definition_6_1_2_iff (e x y : ℝ) :
    LineClose e x y ↔ 0 < e ∧ LineDistance y x ≤ e := by
  change (0 < e ∧ |x-y| ≤ e) ↔ 0 < e ∧ dist y x ≤ e
  rw [dist_comm,Chapter05.RealDistance]
abbrev ReversedDistanceBudget := definition_6_1_2_iff

-- 143:27-28 Rational closeness agrees after all three quantities are cast.
theorem p143_l27 (e x y : ℚ) : LineClose e x y ↔ Close e x y := by
  rw [ReversedDistanceBudget,CastDistance,RationalDistanceSymmetric]
  change (0 < (e:ℝ) ∧ (RationalDistance x y : ℝ) ≤ e) ↔ 0 < e ∧ RationalDistance x y ≤ e
  norm_cast
abbrev CastCloseness := p143_l27

-- 144:4-13 The domain consists of the integer labels from m onward.
abbrev p144_l04 (m : ℤ) := Set.Ici m → ℝ
abbrev RealFrom := p144_l04

abbrev Stream := ℕ → ℝ
def offsets (m : ℤ) (a : RealFrom m) : Stream := a ∘ SequenceLabels m

theorem labelOrder (m : ℤ) (i j : ℕ) : SequenceLabels m i ≤ SequenceLabels m j ↔ i ≤ j := by
  change m + (i:ℤ) ≤ m + (j:ℤ) ↔ i ≤ j
  omega

-- 144:14-17 Steadiness controls every pair, including the first term.
def definition_6_1_3_steady (e : ℝ) (a : Stream) :=
  0 < e ∧ ∀ i j, |a i - a j| ≤ e
abbrev RealSteady := definition_6_1_3_steady

-- 144:18-22 Eventual steadiness controls all pairs beyond one common cutoff.
def definition_6_1_3_tail (e : ℝ) (a : Stream) :=
  0 < e ∧ ∃ N, ∀ i ≥ N, ∀ j ≥ N, |a i - a j| ≤ e
abbrev RealTailSteady := definition_6_1_3_tail

-- 144:18-22 The pair test is exactly steadiness of a shifted stream.
theorem definition_6_1_3_shift (e : ℝ) (a : Stream) :
    RealTailSteady e a ↔ ∃ N, RealSteady e (fun i => a (i+N)) := by
  constructor
  · rintro ⟨p,N,h⟩
    exact ⟨N,p,fun i j => h _ (Nat.le_add_left N i) _ (Nat.le_add_left N j)⟩
  · rintro ⟨N,p,h⟩
    refine ⟨p,N,fun i hi j hj => ?_⟩
    simpa [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using h (i-N) (j-N)
abbrev SteadyShiftCriterion := definition_6_1_3_shift

-- 144:22-24 A Cauchy stream is eventually steady at each positive real tolerance.
abbrev definition_6_1_3 (a : Stream) := CauchySeq a
abbrev RealCauchy := definition_6_1_3

-- 144:25-28 Halving the tolerance converts the weak pair bound to the metric criterion.
theorem p144_l25 (a : Stream) :
    RealCauchy a ↔ ∀ e : ℝ, 0 < e → RealTailSteady e a := by
  rw [RealCauchy, definition_6_1_3, Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h e he
    obtain ⟨N,H⟩ := h e he
    exact ⟨he,N,fun i hi j hj => (H i hi j hj).le⟩
  · intro h e he
    obtain ⟨N,H⟩ := (h _ (half_pos he)).2
    exact ⟨N,fun i hi j hj => (H i hi j hj).trans_lt (half_lt_self he)⟩
abbrev WeakPairCriterion := p144_l25

-- 144:25-28 The common cutoff may be given in the original integer domain, including negative starts.
theorem p144_l25_labels (m : ℤ) (a : RealFrom m) :
    RealCauchy (offsets m a) ↔
      ∀ e : ℝ, 0 < e → ∃ N : Set.Ici m, ∀ i ≥ N, ∀ j ≥ N, |a i-a j| ≤ e := by
  rw [WeakPairCriterion]
  constructor
  · intro h e p
    obtain ⟨N,H⟩ := (h e p).2
    refine ⟨SequenceLabels m N,?_⟩
    intro i hi j hj
    obtain ⟨r,rfl⟩ := (SequenceLabels m).surjective i
    obtain ⟨s,rfl⟩ := (SequenceLabels m).surjective j
    exact H r ((labelOrder _ _ _).mp hi) s ((labelOrder _ _ _).mp hj)
  · intro h e p
    obtain ⟨N,H⟩ := h e p
    obtain ⟨k,rfl⟩ := (SequenceLabels m).surjective N
    exact ⟨p,k,fun i hi j hj => H _ ((labelOrder m k i).mpr hi) _ ((labelOrder m k j).mpr hj)⟩
abbrev CauchyOnIntegerLabels := p144_l25_labels

-- 144:28-30 Both uniform and eventual steadiness agree at rational tolerances.
theorem p144_l28 (a : StreamQ) (e : ℚ) :
    (Steady e a ↔ RealSteady e (fun n => a n)) ∧
    (TailSteady e a ↔ RealTailSteady e (fun n => a n)) := by
  constructor <;> simp only [Steady, definition_5_1_3, RealSteady, definition_6_1_3_steady, TailSteady,
    definition_5_1_6, RealTailSteady, definition_6_1_3_tail, ← Rat.cast_sub, ← Rat.cast_abs,
    Rat.cast_pos, Rat.cast_le] <;> exact Iff.rfl
abbrev CastSteadiness := p144_l28

-- 144:32-54 Rational Cauchy sequences are exactly those Cauchy after embedding.
theorem proposition_6_1_4 (a : StreamQ) :
    RationalCauchy a ↔ RealCauchy (fun n => a n) := by
  rw [RealCauchyBudgets,WeakPairCriterion]
  exact ⟨fun h e he => ⟨he,h e he⟩, fun h e he => (h e he).2⟩
abbrev RationalCauchyBridge := proposition_6_1_4

-- 145:9-13 The whole stream lies in a closed error interval.
def definition_6_1_5_close (a : Stream) (x e : ℝ) :=
  0 < e ∧ ∀ n, |a n - x| ≤ e
abbrev AllCloseTo := definition_6_1_5_close

-- 145:13-17 Some tail lies in the closed error interval.
def definition_6_1_5_tail (a : Stream) (x e : ℝ) :=
  0 < e ∧ ∃ N, ∀ n ≥ N, |a n - x| ≤ e
abbrev TailCloseTo := definition_6_1_5_tail

-- 145:13-17 Eventual closeness is uniform closeness after discarding a finite prefix.
theorem definition_6_1_5_shift (a : Stream) (x e : ℝ) :
    TailCloseTo a x e ↔ ∃ N, AllCloseTo (fun i => a (i+N)) x e := by
  constructor
  · rintro ⟨p,N,h⟩
    exact ⟨N,p,fun i => h _ (Nat.le_add_left N i)⟩
  · rintro ⟨N,p,h⟩
    refine ⟨p,N,fun i hi => ?_⟩
    simpa [Nat.sub_add_cancel hi] using h (i-N)
abbrev CloseShiftCriterion := definition_6_1_5_shift

-- 145:17-19 Convergence to a specified finite real limit.
abbrev definition_6_1_5 (a : Stream) (x : ℝ) := Tendsto a atTop (𝓝 x)
abbrev Approaches := definition_6_1_5

-- 149:35-39 Convergence is precisely the weak epsilon criterion with the index chosen after epsilon.
theorem exercise_6_1_2 (a : Stream) (x : ℝ) :
    Approaches a x ↔ ∀ e : ℝ, 0 < e → ∃ N, ∀ n ≥ N, |a n - x| ≤ e := by
  rw [Approaches,definition_6_1_5,Metric.tendsto_atTop]
  simp only [Real.dist_eq]
  constructor
  · intro h e he
    obtain ⟨N,H⟩ := h e he
    exact ⟨N,fun n hn => (H n hn).le⟩
  · intro h e he
    obtain ⟨N,H⟩ := h _ (half_pos he)
    exact ⟨N,fun n hn => (H n hn).trans_lt (half_lt_self he)⟩
abbrev WeakLimitCriterion := exercise_6_1_2

-- 149:35-39 Express both the cutoff and the universal tail test on the given integer labels.
theorem exercise_6_1_2_labels (m : ℤ) (a : RealFrom m) (x : ℝ) :
    Approaches (offsets m a) x ↔
      ∀ e : ℝ, 0 < e → ∃ N : Set.Ici m, ∀ i ≥ N, |a i-x| ≤ e := by
  rw [WeakLimitCriterion]
  constructor
  · intro h e p
    obtain ⟨N,H⟩ := h e p
    refine ⟨SequenceLabels m N,fun i hi => ?_⟩
    obtain ⟨j,rfl⟩ := (SequenceLabels m).surjective i
    exact H j ((labelOrder m N j).mp hi)
  · intro h e p
    obtain ⟨N,H⟩ := h e p
    obtain ⟨k,rfl⟩ := (SequenceLabels m).surjective N
    exact ⟨k,fun i hi => H _ ((labelOrder m k i).mpr hi)⟩
abbrev LimitOnIntegerLabels := exercise_6_1_2_labels

-- 145:17-21 Equivalence with eventual closeness for each positive tolerance.
theorem definition_6_1_5_iff (a : Stream) (x : ℝ) :
    Approaches a x ↔ ∀ e : ℝ, 0 < e → TailCloseTo a x e :=
  (WeakLimitCriterion a x).trans ⟨fun h e he => ⟨he,h e he⟩,fun h e he => (h e he).2⟩
abbrev AllTailBudgets := definition_6_1_5_iff

def ninesR (n : ℕ) : ℝ := 1 - (1/10 : ℝ)^(n+1)

-- 145:22-25 A tenth works from the first term; a hundredth works only after it.
theorem examples_6_1_6_bounds :
    AllCloseTo ninesR 1 0.1 ∧ ¬AllCloseTo ninesR 1 0.01 ∧ TailCloseTo ninesR 1 0.01 := by
  have h (n : ℕ) : |ninesR n - 1| = (1/10 : ℝ)^(n+1) := by
    rw [ninesR,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  refine ⟨⟨by norm_num,fun n => ?_⟩,fun H => ?_,by norm_num,1,fun n hn => ?_⟩
  · rw [h]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
      (show 1 ≤ n+1 by omega)).trans (by norm_num)
  · have bad := H.2 0
    rw [h] at bad
    norm_num at bad
  · rw [h]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
      (show 2 ≤ n+1 by omega)).trans (by norm_num)
abbrev NinesBudgets := examples_6_1_6_bounds

-- 145:25-27 The one-place-first nines stream converges to one.
theorem examples_6_1_6 : Approaches ninesR 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  unfold ninesR
  simpa [Approaches,definition_6_1_5] using
    (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_add_atTop_iff_nat 1).mpr h)
abbrev NinesLimit := examples_6_1_6

-- 145:28-46 Two distinct candidate limits cannot both work.
theorem proposition_6_1_7 (a : Stream) (x y : ℝ) (h : x ≠ y) :
    ¬(Approaches a x ∧ Approaches a y) :=
  fun H => h (tendsto_nhds_unique H.1 H.2)
abbrev NoDistinctLimits := proposition_6_1_7

-- 146:6-10 Convergence asserts existence, not a preselected value.
def definition_6_1_8 (a : Stream) := ∃ x, Approaches a x
abbrev Converges := definition_6_1_8

-- 146:10-17 Limit selection requires proof of convergence.
def definition_6_1_8_limit (a : Stream) (h : Converges a) := Classical.choose h
abbrev LimitOf := definition_6_1_8_limit

-- 146:13-17 Divergence excludes every finite limit.
def definition_6_1_8_diverges (a : Stream) := ¬Converges a
abbrev Diverges := definition_6_1_8_diverges

-- 146:18-20 The selected value is the unique limit.
theorem p146_l18 (a : Stream) (h : Converges a) (x : ℝ) :
    LimitOf a h = x ↔ Approaches a x := by
  have t : Approaches a (LimitOf a h) := Classical.choose_spec h
  exact ⟨fun e => e ▸ t,fun u => tendsto_nhds_unique t u⟩
abbrev LimitOfIff := p146_l18

-- 149:46-51 Every nonnegative shift preserves and reflects convergence.
theorem exercise_6_1_4 (a : Stream) (c : ℝ) (k : ℕ) :
    Approaches a c ↔ Approaches (fun n => a (n+k)) c :=
  (tendsto_add_atTop_iff_nat k).symm
abbrev ShiftLimit := exercise_6_1_4

-- 149:40-45 Restricting to an arbitrary later integer label leaves the limit test unchanged.
theorem exercise_6_1_3 (m m' : ℤ) (h : m ≤ m') (a : RealFrom m) (c : ℝ) :
    Approaches (offsets m a) c ↔
      Approaches (offsets m' (fun i => a ⟨i.val,h.trans i.property⟩)) c := by
  rw [ShiftLimit _ _ (m'-m).toNat]
  apply iff_of_eq
  apply congrArg (fun s => Approaches s c)
  funext n
  apply congrArg a
  apply Subtype.ext
  change m + ((n + (m'-m).toNat : ℕ) : ℤ) = m' + n
  omega
abbrev RestrictStart := exercise_6_1_3

-- 146:21-25 The existence of a limit also ignores the initial segment.
theorem remark_6_1_9 (a : Stream) (k : ℕ) :
    Converges a ↔ Converges (fun n => a (n+k)) :=
  exists_congr (fun c => ShiftLimit a c k)
abbrev ConvergenceIgnoresPrefix := remark_6_1_9

-- 146:32-38 Renaming the bound index does not alter the limit relation.
theorem remark_6_1_10 (a : Stream) (x : ℝ) :
    Approaches (fun n => a n) x ↔ Approaches (fun k => a k) x := Iff.rfl
abbrev RenameIndex := remark_6_1_10

def unitFrac (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

-- 146:40-147:16 Reciprocals starting at one tend to zero.
theorem proposition_6_1_11 : Approaches unitFrac 0 :=
  tendsto_one_div_add_atTop_nhds_zero_nat
abbrev UnitFractionLimit := proposition_6_1_11

-- 149:30-34 Strict growth across each successive pair implies strict growth across any gap.
theorem exercise_6_1_1 (a : Stream) (h : ∀ n, a n < a (n+1)) : StrictMono a :=
  strictMono_nat_of_lt_succ h
abbrev ConsecutiveGrowth := exercise_6_1_1

-- 149:52-53 Two half-budget comparisons with a common center suffice.
theorem exercise_6_1_5_hint (x y z e : ℝ) (hx : |x-z| ≤ e/2) (hy : |y-z| ≤ e/2) :
    |x-y| ≤ e := by
  rw [abs_sub_comm] at hy
  linarith [abs_sub_le x z y]
abbrev TwoHalfBudgets := exercise_6_1_5_hint

-- 149:52-53 Choose both indices in the same half-budget tail.
theorem exercise_6_1_5 (a : Stream) (h : Converges a) : RealCauchy a := by
  obtain ⟨x,hx⟩ := h
  apply (WeakPairCriterion a).mpr
  intro e he
  obtain ⟨N,H⟩ := (WeakLimitCriterion _ _).mp hx _ (half_pos he)
  exact ⟨he,N,fun i hi j hj => TwoHalfBudgets _ _ _ _ (H i hi) (H j hj)⟩
abbrev CommonTailProof := exercise_6_1_5

-- 147:17-22 Every convergent sequence is Cauchy.
theorem proposition_6_1_12 (a : Stream) : Converges a → RealCauchy a := CommonTailProof a
abbrev ConvergentCauchy := proposition_6_1_12

def alternating (n : ℕ) : ℝ := (-1 : ℝ)^n

-- 147:23-25 The alternating signs violate even the unit budget on every tail.
theorem example_6_1_13 :
    ¬RealTailSteady 1 alternating ∧ ¬RealCauchy alternating ∧ Diverges alternating := by
  have b : ¬RealTailSteady 1 alternating := by
    rintro ⟨_,N,H⟩
    have u := H (2*N) (by omega) (2*N+1) (by omega)
    norm_num [alternating,pow_succ,pow_mul] at u
  have c : ¬RealCauchy alternating := fun h => b ((WeakPairCriterion _).mp h 1 one_pos)
  exact ⟨b,c,mt (ConvergentCauchy _) c⟩
abbrev OscillationObstruction := example_6_1_13

-- 149:59-63 Failure at one tolerance forces a one-sided half-gap on an entire Cauchy tail.
theorem exercise_6_1_6_hint (a : Stream) (x e : ℝ) (ha : RealCauchy a)
    (he : 0 < e) (h : ¬ TailCloseTo a x e) :
    ∃ N, (∀ n ≥ N, x + e/2 < a n) ∨ (∀ n ≥ N, a n < x - e/2) := by
  obtain ⟨N,H⟩ := ((WeakPairCriterion a).mp ha _ (half_pos he)).2
  have bad : ¬∀ n ≥ N, |a n - x| ≤ e := fun u => h ⟨he,N,u⟩
  push Not at bad
  obtain ⟨i,hi,b⟩ := bad
  refine ⟨N,?_⟩
  rcases le_total x (a i) with p|p
  · rw [abs_of_nonneg (sub_nonneg.mpr p)] at b
    exact Or.inl fun n hn => by linarith [(abs_le.mp (H i hi n hn)).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr p)] at b
    exact Or.inr fun n hn => by linarith [(abs_le.mp (H i hi n hn)).1]
abbrev PersistentHalfGap := exercise_6_1_6_hint

-- 149:54-64 Repair the prefix and apply both order bounds for formal limits to exclude the half-gap.
theorem exercise_6_1_6 (a : Rep) : Approaches (fun n => a n) (FormalLimit a) := by
  apply (AllTailBudgets _ _).mpr
  intro e he
  by_contra bad
  obtain ⟨N,H⟩ := PersistentHalfGap _ _ _ ((RationalCauchyBridge _).mp (unpack a)) he bad
  obtain ⟨b,B,E⟩ := RepairPrefix a N (a N)
  rcases H with h|h
  · have q := ClassLowerBound b (FormalLimit a + e/2) (fun n => by
      rw [B]
      split
      · exact (h N le_rfl).le
      · exact (h n (by omega)).le)
    rw [E] at q
    linarith
  · have q := ClassUpperBound b (FormalLimit a - e/2) (fun n => by
      rw [B]
      split
      · exact (h N le_rfl).le
      · exact (h n (by omega)).le)
    rw [E] at q
    linarith
abbrev ClassLimitByContradiction := exercise_6_1_6

-- 147:32-39 The analytic limit of a rational Cauchy stream is its formal class.
theorem proposition_6_1_15 (a : StreamQ) (ha : RationalCauchy a) :
    Approaches (fun n => a n) (FormalLimit (pack a ha)) := ClassLimitByContradiction _
abbrev ClassIsLimit := proposition_6_1_15

end Tao.Analysis1.Chapter06
