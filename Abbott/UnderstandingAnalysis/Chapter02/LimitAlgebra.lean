import Abbott.UnderstandingAnalysis.Chapter02.Frequency
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Polynomial

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

abbrev BoundedSequence (a : ℕ+ → ℝ) := Bornology.IsBounded (Set.range a)

theorem definition_2_3_1 (a : ℕ+ → ℝ) : BoundedSequence a ↔ ∃ M>0, ∀ n, |a n| ≤ M := by
  rw [BoundedSequence,isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨|C|+1,by positivity,fun n => ?_⟩
    have h := hC (a n) ⟨n,rfl⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (by linarith [le_abs_self C])
  · rintro ⟨M,_,hM⟩
    exact ⟨M,fun x ⟨n,hn⟩ => by rw [← hn,Real.norm_eq_abs]; exact hM n⟩
abbrev BoundedSequenceAbsoluteValueDefinition := definition_2_3_1

theorem theorem_P061L024 (a : ℕ+ → ℝ) (M : ℝ) :
    (∀ n, |a n| ≤ M) ↔ Set.range a ⊆ Set.Icc (-M) M := by
  simp only [Set.range_subset_iff,Set.mem_Icc,abs_le]
abbrev BoundedTermsLieInSymmetricClosedInterval := theorem_P061L024

theorem theorem_P061L031 (a : ℕ+ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) :
    ∃ N : ℕ+, ∀ n≥N, |a n| < |L|+1 := by
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 h 1 (by norm_num)
  refine ⟨N,fun n hn => ?_⟩
  have ht := abs_add_le (a n-L) L
  have hh := hN n hn
  simp only [sub_add_cancel] at ht
  linarith
abbrev ConvergentSequenceHasUniformTailBound := theorem_P061L031

theorem theorem_2_3_2 (a : ℕ+ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) : BoundedSequence a := by
  obtain ⟨N,hN⟩ := theorem_P061L031 a L h
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image (fun n => |a n|)).bddAbove
  apply (definition_2_3_1 a).2
  refine ⟨max C (|L|+1),lt_of_lt_of_le (by positivity) (le_max_right _ _),fun n => ?_⟩
  by_cases hn : n<N
  · exact (hC ⟨n,hn,rfl⟩).trans (le_max_left _ _)
  · exact (hN n (le_of_not_gt hn)).le.trans (le_max_right _ _)
abbrev ConvergentSequencesAreBounded := theorem_2_3_2

theorem theorem_2_3_3_i (a : ℕ+ → ℝ) (L c : ℝ) (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n => c*a n) atTop (𝓝 (c*L)) := ha.const_mul c
abbrev LimitOfScalarMultiple := theorem_2_3_3_i

theorem theorem_2_3_3_ii (a b : ℕ+ → ℝ) (L M : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n => a n+b n) atTop (𝓝 (L+M)) := ha.add hb
abbrev LimitOfSum := theorem_2_3_3_ii

theorem theorem_2_3_3_iii (a b : ℕ+ → ℝ) (L M : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n => a n*b n) atTop (𝓝 (L*M)) := ha.mul hb
abbrev LimitOfProduct := theorem_2_3_3_iii

theorem theorem_2_3_3_iv (a b : ℕ+ → ℝ) (L M : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) (hM : M≠0) :
    Tendsto (fun n => a n/b n) atTop (𝓝 (L/M)) := ha.div hb hM
abbrev LimitOfQuotient := theorem_2_3_3_iv

theorem theorem_P064L068 (b : ℕ+ → ℝ) (M : ℝ) (h : Tendsto b atTop (𝓝 M)) (hM : M≠0) :
    ∃ N : ℕ+, ∀ n≥N, |M|/2 < |b n| := by
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 h (|M|/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  have ht := abs_sub_abs_le_abs_sub M (b n)
  rw [abs_sub_comm M] at ht
  linarith
abbrev NonzeroLimitBoundsTailAwayFromZero := theorem_P064L068

theorem theorem_2_3_4_i (a : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (h : ∀ n, 0 ≤ a n) : 0 ≤ L := ge_of_tendsto ha (Eventually.of_forall h)
abbrev NonnegativeSequenceHasNonnegativeLimit := theorem_2_3_4_i

theorem theorem_2_3_4_ii (a b : ℕ+ → ℝ) (L M : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M))
    (h : ∀ n, a n ≤ b n) : L ≤ M := le_of_tendsto_of_tendsto ha hb (Eventually.of_forall h)
abbrev LimitsPreserveWeakOrder := theorem_2_3_4_ii

theorem theorem_2_3_4_iii (a b : ℕ+ → ℝ) (L M c : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    ((∀ n, c ≤ b n) → c ≤ M) ∧ ((∀ n, a n ≤ c) → L ≤ c) :=
  ⟨fun h => ge_of_tendsto hb (Eventually.of_forall h),fun h => le_of_tendsto ha (Eventually.of_forall h)⟩
abbrev LimitsPreserveConstantBounds := theorem_2_3_4_iii

theorem theorem_P065L041 (a b : ℕ+ → ℝ) (L : ℝ) (N : ℕ+)
    (h : ∀ n≥N, a n=b n) : Tendsto a atTop (𝓝 L) ↔ Tendsto b atTop (𝓝 L) := by
  have he : a =ᶠ[atTop] b := eventually_atTop.2 ⟨N,h⟩
  exact ⟨fun ha => ha.congr' he,fun hb => hb.congr' he.symm⟩
abbrev FiniteInitialChangesDoNotAffectLimits := theorem_P065L041

theorem theorem_P066L007 (a : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, 0 ≤ a n) : 0 ≤ L := ge_of_tendsto ha h
abbrev EventuallyNonnegativeSequenceHasNonnegativeLimit := theorem_P066L007

theorem exercise_2_3_1_a (a : ℕ+ → ℝ) (_h : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ha
abbrev SquareRootsOfNonnegativeNullSequenceConverge := exercise_2_3_1_a

theorem exercise_2_3_1_b (a : ℕ+ → ℝ) (L : ℝ) (_h : ∀ n, 0 ≤ a n)
    (ha : Tendsto a atTop (𝓝 L)) : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 (Real.sqrt L)) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp ha
abbrev SquareRootsPreserveLimitsOfNonnegativeSequences := exercise_2_3_1_b

theorem exercise_2_3_3 (a b c : ℕ+ → ℝ) (L : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L))
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n) : Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc
abbrev SqueezeTheorem := exercise_2_3_3

theorem exercise_2_3_8_a (a : ℕ+ → ℝ) (L : ℝ) (p : Polynomial ℝ)
    (ha : Tendsto a atTop (𝓝 L)) : Tendsto (fun n => p.eval (a n)) atTop (𝓝 (p.eval L)) :=
  p.continuous.continuousAt.tendsto.comp ha
abbrev PolynomialsPreserveSequenceLimits := exercise_2_3_8_a

theorem exercise_2_3_10_b (b : ℕ+ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun n => |b n|) atTop (𝓝 |L|) := hb.abs
abbrev AbsoluteValuesPreserveLimits := exercise_2_3_10_b

theorem exercise_2_3_10_c (a b : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (h : Tendsto (fun n => b n-a n) atTop (𝓝 0)) : Tendsto b atTop (𝓝 L) := by
  simpa using h.add ha
abbrev NullDifferenceTransfersConvergence := exercise_2_3_10_c

theorem exercise_2_3_10_d (a b : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, |b n-L| ≤ a n) : Tendsto b atTop (𝓝 L) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 ha ε hε
  refine ⟨N,fun n hn => (h n).trans_lt ?_⟩
  have hh := hN n hn
  simp only [sub_zero] at hh
  exact (le_abs_self (a n)).trans_lt hh
abbrev VanishingErrorBoundForcesConvergence := exercise_2_3_10_d

theorem exercise_2_3_12_a (a : ℕ+ → ℝ) (L : ℝ) (B : Set ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (h : ∀ n, a n ∈ upperBounds B) : L ∈ upperBounds B := by
  intro b hb
  exact ge_of_tendsto ha (Eventually.of_forall (fun n => h n hb))
abbrev LimitOfUpperBoundsIsAnUpperBound := exercise_2_3_12_a

theorem exercise_2_3_12_b (a : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (h : ∀ n, a n ∉ Set.Ioo 0 1) : L ∉ Set.Ioo 0 1 :=
  isOpen_Ioo.isClosed_compl.mem_of_tendsto ha (Eventually.of_forall h)
abbrev ComplementOfOpenIntervalContainsLimits := exercise_2_3_12_b

end Abbott.UnderstandingAnalysis.Chapter02
