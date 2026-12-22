import OSearcoid.MetricSpaces.Chapter06.ExtendedLimits
import OSearcoid.MetricSpaces.Chapter06.Subsequences
import OSearcoid.MetricSpaces.Chapter06.Subspaces
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Metric Filter Chapter02
open scoped Topology

def weave (oddPart evenPart : ℕ → ℝ) (n : ℕ) :=
  if n % 2 = 0 then oddPart (n / 2) else evenPart (n / 2)

@[simp] theorem weaveOdd (a b : ℕ → ℝ) (n : ℕ) : weave a b (2*n) = a n := by
  unfold weave
  rw [if_pos (by omega), show (2*n)/2 = n by omega]

@[simp] theorem weaveEven (a b : ℕ → ℝ) (n : ℕ) : weave a b (2*n+1) = b n := by
  unfold weave
  rw [if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem oddIndices : StrictMono (fun n : ℕ => 2*n) := by intro i j less; dsimp; omega
theorem evenIndices : StrictMono (fun n : ℕ => 2*n+1) := by intro i j less; dsimp; omega

theorem weaveEventually {a b : ℕ → ℝ} {property : ℝ → Prop}
    (odd : ∀ᶠ n in atTop, property (a n)) (even : ∀ᶠ n in atTop, property (b n)) :
    ∀ᶠ n in atTop, property (weave a b n) := by
  obtain ⟨k, both⟩ := eventually_atTop.mp (odd.and even)
  filter_upwards [eventually_ge_atTop (2*k)] with n later
  have branches := both (n/2) (by omega)
  unfold weave
  split
  · exact branches.1
  exact branches.2

theorem weaveLimits {a b : ℕ → ℝ} {u v : ℝ} (odd : Tendsto a atTop (𝓝 u))
    (even : Tendsto b atTop (𝓝 v)) (order : v ≤ u) :
    UpperLimit (weave a b) = u ∧ LowerLimit (weave a b) = v := by
  have topBound := exercise_6_12 (x := weave a b) (z := u) oddIndices
    (by simpa [Function.comp_def] using odd)
  have bottomBound := exercise_6_12 (x := weave a b) (z := v) evenIndices
    (by simpa [Function.comp_def] using even)
  refine ⟨le_antisymm ?_ topBound.2, le_antisymm bottomBound.1 ?_⟩
  · by_contra! greater
    obtain ⟨s, above, below⟩ := EReal.exists_between_coe_real greater
    have high := EReal.coe_lt_coe_iff.mp above
    have bound := weaveEventually (property := fun y => y < s)
      (odd.eventually (gt_mem_nhds high)) (even.eventually (gt_mem_nhds (order.trans_lt high)))
    exact below.not_ge (limsup_le_of_le (h := bound.mono fun _ small =>
      EReal.coe_le_coe_iff.mpr small.le))
  by_contra! smaller
  obtain ⟨s, above, below⟩ := EReal.exists_between_coe_real smaller
  have low := EReal.coe_lt_coe_iff.mp below
  have bound := weaveEventually (property := fun y => s < y)
    (odd.eventually (lt_mem_nhds (low.trans_le order))) (even.eventually (lt_mem_nhds low))
  exact above.not_ge (le_liminf_of_le (h := bound.mono fun _ large =>
    EReal.coe_le_coe_iff.mpr large.le))

def alternatingReciprocal := weave (fun _ => 1) reciprocal

theorem p104_l12 (m : ℕ) : SequenceTail alternatingReciprocal m =
    reciprocal '' {n | m ≤ 2*n+1} ∪ {1} := by
  apply Subset.antisymm
  · rintro _ ⟨i, later, rfl⟩
    change m ≤ i at later
    by_cases parity : i % 2 = 0
    · right; simp [alternatingReciprocal, weave, parity]
    exact Or.inl ⟨i/2, show m ≤ 2*(i/2)+1 by omega, by simp [alternatingReciprocal, weave, parity]⟩
  rintro y (⟨n, later, rfl⟩ | rfl)
  · exact ⟨2*n+1, later, weaveEven _ _ _⟩
  exact ⟨2*m, show m ≤ 2*m by omega, weaveOdd _ _ _⟩
abbrev AlternatingReciprocalTailDescription := p104_l12

theorem example_6_3_2 : UpperLimit alternatingReciprocal = 1 ∧
    LowerLimit alternatingReciprocal = 0 := by
  simpa [alternatingReciprocal] using
    weaveLimits (a := fun _ => 1) tendsto_const_nhds example_6_1_7 zero_le_one
abbrev AlternatingOneAndReciprocalsHaveExtremaOneAndZero := example_6_3_2

theorem p104_l13 (m : ℕ) : upperTail alternatingReciprocal m = 1 ∧
    lowerTail alternatingReciprocal m = 0 := by
  have upper := (iInf_le (upperTail alternatingReciprocal) m)
  have lower := (le_iSup (lowerTail alternatingReciprocal) m)
  rw [← p104_l06, example_6_3_2.1] at upper
  rw [← p104_l08, example_6_3_2.2] at lower
  have bounds (n : ℕ) : extended alternatingReciprocal n ∈ Icc (0 : EReal) 1 := by
    have real : alternatingReciprocal n ∈ Ioc (0 : ℝ) 1 := by
      unfold alternatingReciprocal weave
      split
      · exact ⟨zero_lt_one, le_rfl⟩
      exact reciprocalBounds _
    exact ⟨by simpa [extended] using EReal.coe_le_coe_iff.mpr real.1.le,
      by simpa [extended] using EReal.coe_le_coe_iff.mpr real.2⟩
  exact ⟨le_antisymm (iSup₂_le fun n _ => (bounds n).2) upper,
    le_antisymm lower (le_iInf₂ fun n _ => (bounds n).1)⟩
abbrev EveryAlternatingReciprocalTailHasSameExtrema := p104_l13

def signedReciprocal (n : ℕ) := (-1 : ℝ)^(n+1) / ((n : ℝ)+1)
def signedWeave := weave signedReciprocal (fun _ => 1)

theorem signedSize (n : ℕ) : |signedReciprocal n| = reciprocal n := by
  simp [signedReciprocal, reciprocal, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (n : ℝ)+1)]

theorem signedLimit : Tendsto signedReciprocal atTop (𝓝 0) := by
  rw [theorem_6_1_4]
  simpa [Real.dist_eq, signedSize] using example_6_1_7

theorem example_6_7_5_even :
    {n | signedWeave n = 1}.Infinite ∧
    ∀ selection : ℕ → ℕ, StrictMono selection →
      Tendsto (fun n => signedWeave (2*selection n+1)) atTop (𝓝 1) := by
  refine ⟨Nat.frequently_atTop_iff_infinite.mp (frequently_atTop.mpr fun m =>
    ⟨2*m+1, by omega, weaveEven _ _ _⟩), ?_⟩
  intro selection _
  simp only [signedWeave, weaveEven]
  exact tendsto_const_nhds
abbrev RepeatedOnesAndAllEvenSubsequences := example_6_7_5_even

theorem example_6_7_5_odd :
    Tendsto (fun n => signedWeave (2*n+2)) atTop (𝓝 0) ∧
    0 ∉ range signedWeave ∧ 0 ∈ AccumulationPoints (range signedWeave) := by
  have shifted : Tendsto (fun n => signedWeave (2*n+2)) atTop (𝓝 0) := by
    simp only [show ∀ n : ℕ, 2*n+2 = 2*(n+1) from fun _ => by omega, signedWeave, weaveOdd]
    exact (tendsto_add_atTop_iff_nat 1).mpr signedLimit
  have omitted : 0 ∉ range signedWeave := by
    rintro ⟨n, equality⟩
    unfold signedWeave weave at equality
    split at equality
    · exact (div_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (by positivity)) equality
    exact one_ne_zero equality
  exact ⟨shifted, omitted, (theorem_2_6_4_i omitted).mpr
    (exercise_6_11 ⟨fun n => 2*n+2, by intro i j less; dsimp; omega, shifted⟩)⟩
abbrev SignedOddTailApproachesAnOmittedAccumulationPoint := example_6_7_5_odd

theorem p110_l30 : (1 : ℝ) ∉ AccumulationPoints (range signedWeave) := by
  intro adjacent
  obtain ⟨_, ⟨n, rfl⟩, different, near⟩ := accumulation_iff.mp adjacent (1/2) (by norm_num)
  rw [Real.dist_eq] at near
  have large := (abs_lt.mp near).2
  unfold signedWeave weave at different large
  by_cases parity : n % 2 = 0
  · rw [if_pos parity] at large
    by_cases first : n/2 = 0
    · norm_num [first, signedReciprocal] at large
    have bound : reciprocal (n/2) ≤ 1/2 := by
      unfold reciprocal
      apply one_div_le_one_div_of_le (by norm_num)
      have positive : (1 : ℝ) ≤ ↑(n/2) := by exact_mod_cast (show 1 ≤ n/2 by omega)
      linarith
    linarith [le_abs_self (signedReciprocal (n/2)), signedSize (n/2)]
  exact different (if_neg parity)
abbrev InfinitelyRepeatedOneIsIsolatedInSignedRange := p110_l30

theorem example_6_7_5_limits (z : ℝ) : subsequenceLimit signedWeave z ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro limit
    by_contra neither
    have misses := not_or.mp neither
    have outside : ∀ᶠ n in atTop, signedWeave n ∉ ball z (dist z 0 / 2) ∨ signedWeave n = 1 := by
      apply weaveEventually (property := fun y => y ∉ ball z (dist z 0 / 2) ∨ y = 1)
      · have separated : dist z 0 / 2 < dist (0 : ℝ) z := by
          rw [dist_comm 0]; linarith [dist_pos.mpr misses.1]
        exact ((signedLimit.dist (tendsto_const_nhds (x := z))).eventually
          (lt_mem_nhds separated)).mono fun _ far => Or.inl (not_lt.mpr far.le)
      exact Eventually.of_forall fun _ => Or.inr rfl
    have radius := lt_min (half_pos (dist_pos.mpr misses.1)) (dist_pos.mpr misses.2)
    obtain ⟨n, inside, other⟩ := ((Nat.frequently_atTop_iff_infinite.mpr
      (theorem_6_7_2_ii.mp limit _ radius)).and_eventually outside).exists
    have both := lt_min_iff.mp (mem_ball.mp inside)
    rcases other with far | one
    · exact far both.1
    rw [one, dist_comm (1 : ℝ) z] at both
    exact lt_irrefl _ both.2
  rintro (rfl | rfl)
  · exact theorem_6_7_2_v.mpr (Or.inr example_6_7_5_odd.2.2)
  exact theorem_6_7_2_v.mpr (Or.inl example_6_7_5_even.1)
abbrev OnlyZeroAndOneAreSignedWeaveSubsequenceLimits := example_6_7_5_limits

theorem example_6_7_5 : LowerLimit signedWeave = 0 ∧ UpperLimit signedWeave = 1 ∧
    ¬ ∃ z, Tendsto signedWeave atTop (𝓝 z) := by
  have lower := (exercise_6_12 (x := signedWeave) (z := 0) oddIndices
    (by simpa [Function.comp_def, signedWeave] using signedLimit)).1
  have upper := (exercise_6_12 (x := signedWeave) (z := 1) evenIndices
    (by simp only [Function.comp_def, signedWeave, weaveEven]; exact tendsto_const_nhds)).2
  have atLeast : (0 : EReal) ≤ LowerLimit signedWeave := by
    by_contra! less
    obtain ⟨s, above, below⟩ := EReal.exists_between_coe_real less
    have negative : s < 0 := by exact_mod_cast below
    have eventuallyAbove := weaveEventually (b := fun _ => 1) (property := fun y => s < y)
      (signedLimit.eventually (lt_mem_nhds negative)) (Eventually.of_forall fun _ => negative.trans zero_lt_one)
    exact above.not_ge (le_liminf_of_le (h := eventuallyAbove.mono fun _ bound =>
      EReal.coe_le_coe_iff.mpr bound.le))
  have atMost : UpperLimit signedWeave ≤ 1 := by
    apply limsup_le_of_le (h := ?_)
    refine Eventually.of_forall fun n => ?_
    have bound : signedWeave n ≤ 1 := by
      unfold signedWeave weave
      split
      · exact (le_abs_self _).trans ((signedSize _).trans_le (reciprocalBounds _).2)
      exact le_rfl
    simpa [extended] using EReal.coe_le_coe_iff.mpr bound
  have infimum := le_antisymm (show LowerLimit signedWeave ≤ 0 by simpa using lower) atLeast
  have supremum := le_antisymm atMost (show 1 ≤ UpperLimit signedWeave by simpa using upper)
  refine ⟨infimum, supremum, ?_⟩
  rintro ⟨z, limit⟩
  obtain ⟨low, high⟩ := p110_l26.mp limit
  exact zero_ne_one (infimum.symm.trans (low.trans (high.symm.trans supremum)))
abbrev SignedWeaveOscillatesBetweenDistinctExtremalLimits := example_6_7_5

def escapingWeave := weave (fun n => (n : ℝ)+1) (fun _ => 0)

theorem p300_l11 (n : ℕ) : escapingWeave (2*n) = (n : ℝ)+1 ∧ escapingWeave (2*n+1) = 0 :=
  ⟨weaveOdd _ _ _, weaveEven _ _ _⟩
abbrev AlternatingCountsAndZeros := p300_l11

theorem exercise_6_1 :
    (⋂ k, closure (SequenceTail escapingWeave k)) = {0} ∧
      ¬ ∃ z, Tendsto escapingWeave atTop (𝓝 z) := by
  have onlyZero (z : ℝ) (member : ∀ k, z ∈ closure (SequenceTail escapingWeave k)) : z = 0 := by
    obtain ⟨k, large⟩ := exists_nat_gt z
    have contained : SequenceTail escapingWeave (2*k) ⊆ ({0} : Set ℝ) ∪ Ici (k : ℝ) := by
      rintro _ ⟨n, later, rfl⟩
      change 2*k ≤ n at later
      unfold escapingWeave weave
      split
      · right
        have bound : (k : ℝ) ≤ ↑(n/2) := by exact_mod_cast (show k ≤ n/2 by omega)
        exact bound.trans (le_add_of_nonneg_right zero_le_one)
      exact Or.inl rfl
    exact (closure_minimal contained (isClosed_singleton.union isClosed_Ici)
      (member (2*k))).resolve_right large.not_ge
  refine ⟨Subset.antisymm (fun z belongs => onlyZero z (mem_iInter.mp belongs)) ?_, ?_⟩
  · apply singleton_subset_iff.mpr
    exact mem_iInter.mpr fun k => subset_closure
      ⟨2*k+1, show k ≤ 2*k+1 by omega, (p300_l11 k).2⟩
  rintro ⟨z, limit⟩
  obtain ⟨k, large⟩ := exists_nat_gt (z+1)
  obtain ⟨n, later, near⟩ := ((eventually_ge_atTop k).and
    ((theorem_6_7_1 limit oddIndices).eventually (gt_mem_nhds (lt_add_one z)))).exists
  change escapingWeave (2*n) < z+1 at near
  rw [(p300_l11 n).1] at near
  linarith [Nat.cast_le (α := ℝ) |>.mpr later]
abbrev SingletonTailClosureIntersectionWithoutConvergence := exercise_6_1

def halfRecursion := weave (fun n => 1 - (1/2 : ℝ)^n) (fun n => (1 - (1/2 : ℝ)^n)/2)

theorem exercise_6_2_definition : halfRecursion 0 = 0 ∧
    ∀ n, halfRecursion (2*n+1) = halfRecursion (2*n)/2 ∧
      halfRecursion (2*n+2) = halfRecursion (2*n+1) + 1/2 := by
  refine ⟨by norm_num [halfRecursion, weave], fun n => ?_⟩
  rw [show 2*n+2 = 2*(n+1) by omega]
  unfold halfRecursion
  rw [weaveEven, weaveOdd, weaveOdd]
  refine ⟨rfl, ?_⟩
  change 1 - (1/2 : ℝ)^(n+1) = (1 - (1/2 : ℝ)^n)/2 + 1/2
  rw [pow_succ]
  ring
abbrev ClosedFormSatisfiesTheAlternatingHalfRecursion := exercise_6_2_definition

private theorem halfLimits : UpperLimit halfRecursion = 1 ∧
    LowerLimit halfRecursion = ((1/2 : ℝ) : EReal) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have odd : Tendsto (fun n : ℕ => 1 - (1/2 : ℝ)^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub decay
  simpa [halfRecursion] using weaveLimits odd (odd.div_const 2) (by norm_num)

theorem exercise_6_2_sup : UpperLimit halfRecursion = 1 := halfLimits.1
abbrev AlternatingHalfRecursionUpperLimitIsOne := exercise_6_2_sup

theorem exercise_6_2_inf : LowerLimit halfRecursion = ((1/2 : ℝ) : EReal) := halfLimits.2
abbrev AlternatingHalfRecursionLowerLimitIsHalf := exercise_6_2_inf

end OSearcoid.MetricSpaces.Chapter06
