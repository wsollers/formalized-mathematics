import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# §3.3 · Unordered real sums

The index type carries no ordering. Only the finite subsets used for
approximation are ordered, by inclusion. For sequences `a 0` represents `a₁`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

variable {ι κ : Type*}

abbrev definition_3_2 (a : ι → ℝ) (x : ℝ) : Prop := HasSum a x
abbrev UnorderedSum := @definition_3_2

theorem p135_l20 (a : ι → ℝ) (x : ℝ) :
    HasSum a x ↔ ∀ ε : ℝ, 0 < ε → ∃ I : Finset ι, ∀ J : Finset ι, I ⊆ J →
      |(∑ i ∈ J, a i) - x| < ε := by
  change Tendsto (fun J : Finset ι => ∑ i ∈ J, a i) atTop (𝓝 x) ↔ _
  simp only [Metric.tendsto_nhds, eventually_atTop, Real.dist_eq, Finset.le_eq_subset]

abbrev UnorderedSumEpsilonCriterion := @p135_l20

abbrev p135_l37 (a : ι → ℝ) : Prop := ¬ Summable a
abbrev UnorderedDivergence := @p135_l37

theorem p134_l23 {a : ℕ → ℝ} {x : ℝ} (ha : HasSum a x) :
    Tendsto (fun n => ∑ i ∈ range (n + 1), a i) atTop (𝓝 x) := by
  exact (tendsto_add_atTop_iff_nat (f := fun n => ∑ i ∈ range n, a i) 1).2
    ha.tendsto_sum_nat

abbrev UnorderedSumAlongNonemptyPrefixes := @p134_l23

theorem p134_l26 {a : ℤ → ℝ} {x : ℝ} (ha : HasSum a x) :
    Tendsto (fun n : ℕ => ∑ i ∈ Icc (-(n : ℤ)) n, a i) atTop (𝓝 x) := by
  exact ha.comp Finset.tendsto_Icc_neg

abbrev UnorderedSumAlongSymmetricIntervals := @p134_l26

theorem theorem_3_4 (a : ι → ℝ) :
    Summable a ↔ ∀ ε : ℝ, 0 < ε → ∃ I : Finset ι, ∀ J : Finset ι,
      Disjoint J I → |∑ i ∈ J, a i| < ε := by
  simpa only [Real.norm_eq_abs] using (summable_iff_vanishing_norm (f := a))

abbrev UnorderedCauchyCriterion := @theorem_3_4

theorem theorem_3_5 {a : ι → ℝ} (ha : Summable a) :
    Set.Countable {i | a i ≠ 0} := by
  exact ha.countable_support

abbrev CountableSupportOfUnorderedSum := @theorem_3_5

theorem p139_l14 {f : ↥(Set.Icc (0 : ℝ) 1) → ℝ} (hf : Summable f) :
    Set.Countable {x | f x ≠ 0} := by
  exact theorem_3_5 hf

abbrev CountableSupportOnUnitInterval := @p139_l14

theorem p140_l04 {a : ι → ℝ} (ha : Summable a) :
    Set.Countable {x ∈ Set.range a | x ≠ 0} := by
  apply ((theorem_3_5 ha).image a).mono
  rintro x ⟨⟨i, rfl⟩, hi⟩
  exact ⟨i, hi, rfl⟩

abbrev CountablyManyNonzeroValues := @p140_l04

theorem note_40 {a : ℕ → ℝ} {x y : ℝ} (hx : Tendsto a atTop (𝓝 x))
    (hy : Tendsto a atTop (𝓝 y)) : x = y := by
  exact tendsto_nhds_unique hx hy

abbrev SequenceUniquenessForUnorderedSums := @note_40

theorem exercise_3_3_1 {a : ι → ℝ} {x y : ℝ} (hx : HasSum a x) (hy : HasSum a y) :
    x = y := by
  exact hx.unique hy

abbrev UnorderedSumUnique := @exercise_3_3_1

theorem note_41 {a : ℕ → ℝ} {x : ℝ} (hx : Tendsto a atTop (𝓝 x)) :
    BddAbove (Set.range fun n => |a n|) := by
  simpa only [Real.norm_eq_abs] using hx.norm.bddAbove_range

abbrev SequenceBoundForUnorderedSums := @note_41

theorem exercise_3_3_2 {a : ι → ℝ} (ha : Summable a) :
    ∃ M : ℝ, 0 < M ∧ ∀ I : Finset ι, |∑ i ∈ I, a i| ≤ M := by
  refine ⟨max 1 (∑' i, |a i|), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun I => ?_⟩
  exact (abs_sum_le_sum_abs a I).trans
    ((ha.abs.sum_le_tsum I (fun i _ => abs_nonneg (a i))).trans (le_max_right _ _))

abbrev UnorderedFiniteSumsBounded := @exercise_3_3_2

theorem note_42 {a : ℕ → ℝ} (ha : Monotone a) (hb : BddAbove (Set.range a)) :
    ∃ x : ℝ, Tendsto a atTop (𝓝 x) := by
  exact ⟨_, tendsto_atTop_ciSup ha hb⟩

abbrev MonotoneLimitForUnorderedSums := @note_42

theorem exercise_3_3_3 {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {M : ℝ} (_hM : 0 < M)
    (hb : ∀ I : Finset ι, ∑ i ∈ I, a i ≤ M) : Summable a := by
  exact summable_of_sum_le ha hb

abbrev BoundedNonnegativeFiniteSumsConverge := @exercise_3_3_3

theorem exercise_3_3_4 {a : ι → ℝ} (ha : Summable a) (J : Set ι) :
    Summable (fun j : J => a j) := by
  exact ha.subtype (· ∈ J)

abbrev UnorderedSubsumConverges := @exercise_3_3_4

theorem exercise_3_3_5 {a : ι → ℝ} {x : ℝ} (ha : HasSum a x) (h : ∀ i, 0 ≤ a i) :
    IsLUB (Set.range fun J : Finset ι => ∑ i ∈ J, a i) x := by
  exact isLUB_hasSum h ha

abbrev NonnegativeUnorderedSumIsLeastUpperBound := @exercise_3_3_5

theorem exercise_3_3_6_a {a b : ι → ℝ} {x y : ℝ} (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun i => a i + b i) (x + y) := by
  exact ha.add hb

abbrev AddUnorderedSums := @exercise_3_3_6_a

theorem exercise_3_3_6_b {a : ι → ℝ} {x : ℝ} (ha : HasSum a x) (c : ℝ) :
    HasSum (fun i => c * a i) (c * x) := by
  exact ha.mul_left c

abbrev ScaleUnorderedSum := @exercise_3_3_6_b

theorem exercise_3_3_6_c {a : ι → ℝ} {b : κ → ℝ} {x y : ℝ}
    (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun p : ι × κ => a p.1 * b p.2) (x * y) ∧
    HasSum (fun i => ∑' j, a i * b j) (x * y) ∧
    HasSum (fun j => ∑' i, a i * b j) (x * y) := by
  refine ⟨ha.mul hb ?_, (ha.mul_right y).congr_fun (fun i => (hb.mul_left (a i)).tsum_eq),
    (hb.mul_left x).congr_fun (fun j => (ha.mul_right (b j)).tsum_eq)⟩
  apply summable_mul_of_summable_norm
  · simpa only [Real.norm_eq_abs] using ha.summable.abs
  · simpa only [Real.norm_eq_abs] using hb.summable.abs

abbrev ProductAndBothOrdersOfUnorderedSums := @exercise_3_3_6_c

theorem exercise_3_3_7 {a : ι → ℝ} {I J : Set ι} {x y : ℝ}
    (hi : HasSum (fun i : I => a i) x) (hj : HasSum (fun j : J => a j) y) :
    ∃ u v : ℝ, HasSum (fun i : ↥(I ∪ J) => a i) u ∧
      HasSum (fun i : ↥(I ∩ J) => a i) v ∧ u + v = x + y := by
  classical
  have hI : HasSum (I.indicator a) x := (hasSum_subtype_iff_indicator (f := a) (s := I)).mp hi
  have hJ : HasSum (J.indicator a) y := (hasSum_subtype_iff_indicator (f := a) (s := J)).mp hj
  have hIJ : Summable ((I ∩ J).indicator a) := by
    apply (hI.summable.indicator J).congr
    intro i
    by_cases h : i ∈ J <;> simp [Set.indicator, h]
  refine ⟨x + y - ∑' i, (I ∩ J).indicator a i, ∑' i, (I ∩ J).indicator a i, ?_,
    (hasSum_subtype_iff_indicator (f := a) (s := I ∩ J)).mpr hIJ.hasSum, sub_add_cancel _ _⟩
  apply (hasSum_subtype_iff_indicator (f := a) (s := I ∪ J)).mpr
  apply ((hI.add hJ).sub hIJ.hasSum).congr_fun
  intro i
  by_cases h : i ∈ I <;> by_cases k : i ∈ J <;> simp [Set.indicator, h, k]

abbrev UnorderedSumInclusionExclusion := @exercise_3_3_7

theorem exercise_3_3_8 (σ : ι → κ) (hσ : Function.Bijective σ) (a : κ → ℝ) (x : ℝ) :
    HasSum a x ↔ HasSum (fun i => a (σ i)) x := by
  exact (Equiv.ofBijective σ hσ).hasSum_iff.symm

abbrev UnorderedSumUnderBijection := @exercise_3_3_8

theorem note_44 (x : ℝ) :
    x = max x 0 - max (-x) 0 ∧ |x| = max x 0 + max (-x) 0 := by
  simpa only [posPart_def, negPart_def, sup_eq_max] using
    And.intro (posPart_sub_negPart x).symm (posPart_add_negPart x).symm

abbrev SignedAndAbsolutePartIdentities := note_44

theorem exercise_3_3_11_a (a : ι → ℝ) :
    Summable a ↔ Summable (fun i => max (a i) 0) ∧ Summable (fun i => max (-a i) 0) := by
  constructor
  · intro ha
    exact ⟨ha.abs.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun i => max_le (le_abs_self _) (abs_nonneg _)),
      ha.abs.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun i => max_le (neg_le_abs _) (abs_nonneg _))⟩
  · rintro ⟨hp, hn⟩
    exact (hp.sub hn).congr (fun i => (note_44 (a i)).1.symm)

abbrev UnorderedSummabilityIffBothParts := @exercise_3_3_11_a

theorem exercise_3_3_11_b {a : ι → ℝ} (ha : Summable a) :
    HasSum a ((∑' i, max (a i) 0) - ∑' i, max (-a i) 0) := by
  obtain ⟨hp, hn⟩ := (exercise_3_3_11_a a).mp ha
  exact (hp.hasSum.sub hn.hasSum).congr_fun (fun i => (note_44 (a i)).1)

abbrev UnorderedSumAsDifferenceOfParts := @exercise_3_3_11_b

theorem exercise_3_3_11_c {a : ι → ℝ} (ha : Summable a) :
    HasSum (fun i => |a i|) ((∑' i, max (a i) 0) + ∑' i, max (-a i) 0) := by
  obtain ⟨hp, hn⟩ := (exercise_3_3_11_a a).mp ha
  exact (hp.hasSum.add hn.hasSum).congr_fun (fun i => (note_44 (a i)).2)

abbrev AbsoluteUnorderedSumAsSumOfParts := @exercise_3_3_11_c

end Bruckner.ElementaryRealAnalysis.Chapter03
