import Bruckner.ElementaryRealAnalysis.Chapter01.Density
import Bruckner.ElementaryRealAnalysis.Chapter04.OpenClosed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences

/-! §6.2. Density in a set does not require containment in that set.
The rational grid also works when the left endpoint is zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04 Filter
open scoped Topology

theorem p374_l04 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 1 < (q : ℝ) * (b - a) ∧
      IsLeast {m : ℤ | (q : ℝ) * a < m} p ∧ 0 < p ∧
      (p : ℝ) - 1 ≤ (q : ℝ) * a ∧ (p : ℝ) / q ∈ Ioo a b := by
  obtain ⟨n, p, _, hgap, hp, hp', hlo, hhi, hb⟩ := Chapter01.p042_l25 a b hab
  have hlt : ((n : ℝ) + 1) * a < p := by linarith
  refine ⟨n + 1, p, Nat.succ_pos n, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨by linarith, ⟨hlt, ?_⟩, ?_, by linarith, hlo, hhi.trans_lt hb⟩
  · intro m hm
    change ((n : ℝ) + 1) * a < m at hm
    have h : (p : ℝ) < (m : ℝ) + 1 := by linarith
    have h' : p < m + 1 := by exact_mod_cast h
    exact Int.lt_add_one_iff.mp h'
  · have h : (0 : ℝ) < p := (mul_nonneg (by positivity) ha).trans_lt hlt
    exact_mod_cast h

abbrev LeastNumeratorOnFineRationalGrid := @p374_l04

private theorem nonnegativeGrid {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo a b := by
  obtain ⟨q, p, _, _, _, _, _, hp⟩ := p374_l04 ha hab
  exact ⟨(p : ℚ) / q, by simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hp⟩

theorem p374_l17 {a b : ℝ} (ha : a < 0) (hab : a < b) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo a b := by
  rcases lt_or_ge 0 b with hb | hb
  · exact ⟨0, by simpa only [Rat.cast_zero, mem_Ioo] using And.intro ha hb⟩
  · obtain ⟨r, hr, hr'⟩ := nonnegativeGrid (neg_nonneg.mpr hb) (neg_lt_neg hab)
    refine ⟨-r, ?_⟩
    rw [Rat.cast_neg, mem_Ioo]
    constructor <;> linarith

abbrev ZeroOrReflectedRationalWitness := @p374_l17

theorem p373_l14 {a b : ℝ} (hab : a < b) : (Ioo a b ∩ RationalPoints).Nonempty := by
  obtain ⟨r, hr⟩ := (lt_or_ge a 0).elim (fun h => p374_l17 h hab)
    (fun h => nonnegativeGrid h hab)
  exact ⟨r, hr, r, rfl⟩

abbrev OpenIntervalsContainRationals := @p373_l14

theorem definition_6_1 (A : Set ℝ) :
    Dense A ↔ ∀ a b : ℝ, a < b → (A ∩ Ioo a b).Nonempty := by
  exact Chapter01.definition_1_14 A

abbrev RealDensityByIntersection := definition_6_1

abbrev definition_6_2 (A B : Set ℝ) := B ⊆ closure A
abbrev DenseIn := definition_6_2

theorem p375_l04 (A : Set ℝ) :
    (Dense A ↔ DenseIn A univ) ∧ DenseIn RationalPoints RationalPointsᶜ := by
  exact ⟨⟨fun h x _ => h x, fun h x => h (mem_univ x)⟩, fun x _ => Chapter01.theorem_1_15 x⟩

abbrev FullLineDensityAndRationalsDenseInIrrationals := p375_l04

theorem exercise_6_2_1 (A B : Set ℝ) :
    DenseIn A B ↔ ∀ a b : ℝ, a < b → (Ioo a b ∩ B).Nonempty → (Ioo a b ∩ A).Nonempty := by
  constructor
  · rintro h a b _ ⟨x, hx, hxB⟩
    exact mem_closure_iff.mp (h hxB) _ isOpen_Ioo hx
  · intro h x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, ⟨hy, hy'⟩, hyA⟩ := h (x - ε) (x + ε) (by linarith)
      ⟨x, ⟨by linarith, by linarith⟩, hx⟩
    refine ⟨y, hyA, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

abbrev RelativeDensityByOpenIntervals := exercise_6_2_1

theorem exercise_6_2_2 (A : Set ℝ) : DenseIn A (closure A) := by
  exact Subset.rfl

abbrev DenseInOwnClosure := exercise_6_2_2

theorem exercise_6_2_3 {A B C : Set ℝ} (h : DenseIn A B) (hs : C ⊆ B) : DenseIn A C := by
  exact hs.trans h

abbrev RestrictTargetOfDensity := @exercise_6_2_3

theorem exercise_6_2_4 :
    (∀ A B : Set ℝ, A ⊆ B → DenseIn A B → closure A = closure B) ∧
    ∃ A B : Set ℝ, DenseIn A B ∧ ¬ A ⊆ B ∧ closure A ≠ closure B := by
  constructor
  · intro A B hsub hd
    exact Subset.antisymm (closure_mono hsub) (closure_minimal hd isClosed_closure)
  · exact ⟨univ, ∅, empty_subset _, by simp, by simp⟩

abbrev EqualClosuresNeedContainment := exercise_6_2_4

theorem exercise_6_2_5 : DenseIn RationalPointsᶜ RationalPoints := by
  exact fun x _ => (show Dense RationalPointsᶜ from dense_irrational) x

abbrev IrrationalsDenseInRationals := exercise_6_2_5

theorem exercise_6_2_6_a : DenseIn CountingPoints CountingPoints := by
  exact subset_closure

abbrev CountingNumbersDenseInThemselves := exercise_6_2_6_a

private theorem zeroNotInCountingClosure : (0 : ℝ) ∉ closure CountingPoints := by
  rw [example_4_10_4.closure_eq]
  rintro ⟨n, hn⟩
  exact (show 0 < (n : ℝ) + 1 by positivity).ne' hn

theorem exercise_6_2_6_b : ¬ DenseIn CountingPoints (range ((↑) : ℤ → ℝ)) := by
  exact fun h => zeroNotInCountingClosure (h ⟨0, Int.cast_zero⟩)

abbrev CountingNumbersNotDenseInIntegers := exercise_6_2_6_b

theorem exercise_6_2_6_c : ¬ DenseIn CountingPoints RationalPoints := by
  exact fun h => zeroNotInCountingClosure (h ⟨0, Rat.cast_zero⟩)

abbrev CountingNumbersNotDenseInRationals := exercise_6_2_6_c

theorem exercise_6_2_6_d :
    DenseIn {x : ℝ | ∃ (m : ℤ) (n : ℕ), x = (m : ℝ) / 2 ^ (n + 1)} RationalPoints := by
  exact fun x _ => Chapter01.exercise_1_9_6 x

abbrev DyadicsDenseInRationals := exercise_6_2_6_d

theorem exercise_6_2_7 (A B : Set ℝ) :
    DenseIn A B ↔ ∀ b ∈ B, ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 b) := by
  exact ⟨fun h _ hb => mem_closure_iff_seq_limit.mp (h hb),
    fun h b hb => mem_closure_iff_seq_limit.mpr (h b hb)⟩

abbrev RelativeDensityBySequences := exercise_6_2_7

theorem exercise_6_2_8 :
    let A := range fun q : ℚ => (q : ℝ) + Real.sqrt 2
    A.Countable ∧ A ⊆ RationalPointsᶜ ∧ DenseIn A RationalPointsᶜ := by
  intro A
  refine ⟨countable_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact irrational_sqrt_two.ratCast_add q
  · have hd : Dense A := by
      apply (Chapter01.definition_1_14 A).mpr
      intro a b hab
      obtain ⟨q, hq, hq'⟩ := Chapter01.p042_l09 _ _ (sub_lt_sub_right hab (Real.sqrt 2))
      exact ⟨_, ⟨q, rfl⟩, by linarith, by linarith⟩
    exact fun x _ => hd x

abbrev CountableIrrationalTranslateDenseInIrrationals := exercise_6_2_8

theorem exercise_6_2_9 :
    StrictMono Real.exp ∧ Continuous Real.exp ∧ Dense RationalPoints ∧
      ¬ Dense (Real.exp '' RationalPoints) := by
  refine ⟨Real.exp_strictMono, Real.continuous_exp, Chapter01.theorem_1_15, ?_⟩
  intro hd
  obtain ⟨_, ⟨x, _, rfl⟩, _, hx⟩ := hd.exists_between (by norm_num : (-1 : ℝ) < 0)
  exact (Real.exp_pos x).not_gt hx

abbrev IncreasingContinuousMapCanLoseFullDensity := exercise_6_2_9

theorem note_147 {f : ℝ → ℝ} {E : Set ℝ} (hf : Continuous f) (he : Dense E) :
    DenseIn (f '' E) (range f) ∧ (Function.Surjective f → Dense (f '' E)) := by
  exact ⟨hf.range_subset_closure_image_dense he, fun hs => hs.denseRange.dense_image hf he⟩

abbrev DenseImageInRangeAndUnderSurjections := @note_147

theorem exercise_6_2_10 (B : Set ℝ) : ∃ A ⊆ B, A.Countable ∧ DenseIn A B := by
  have hs : TopologicalSpace.IsSeparable B :=
    ⟨RationalPoints, countable_range _, fun x _ => Chapter01.theorem_1_15 x⟩
  exact hs.exists_countable_dense_subset

abbrev EveryRealSubsetContainsACountableDenseSubset := exercise_6_2_10

end Bruckner.ElementaryRealAnalysis.Chapter06
