import Abbott.UnderstandingAnalysis.Chapter03.MixedSets
import Abbott.UnderstandingAnalysis.Chapter03.IrrationalSets
import Mathlib.Topology.Instances.Rat

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem theorem_P099L026 : ¬ (cantorSet \ RationalPoints).Countable := by
  intro h
  letI := theorem_P099L023
  apply not_countable (α := cantorSet)
  exact countable_coe_iff.mpr ((h.union (countable_range ((↑) : ℚ → ℝ))).mono (by
    intro x hx
    by_cases hr : x ∈ RationalPoints
    · exact Or.inr hr
    · exact Or.inl ⟨hx,hr⟩))
abbrev CantorIrrationalPoints := @theorem_P099L026

theorem theorem_P100L049 : (fun x : ℝ => 3*x) '' cantorSet = cantorSet ∪ (fun x => 2+x) '' cantorSet := by
  conv_lhs => rw [cantorSet_eq_union_halves,image_union,image_image,image_image]
  simp [show (fun x : ℝ => 3*(x/3)) = id by ext; simp; ring,
    show (fun x : ℝ => 3*((2+x)/3)) = (fun x => 2+x) by ext; ring]
abbrev CantorScaledCopies := @theorem_P100L049

theorem theorem_P103L045 (a b : ℝ) (h : a < b) : closure (Ioo a b) = Icc a b := closure_Ioo h.ne
abbrev ClosureOfOpenInterval := @theorem_P103L045

theorem definition_P107L057 (A : Set ℝ) : interior A = {x ∈ A | ∃ ε > 0, ball x ε ⊆ A} := by
  ext x
  exact ⟨fun h => ⟨interior_subset h,Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)⟩,
    fun h => mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr h.2)⟩
abbrev InteriorNeighborhoods := @definition_P107L057

theorem definition_P107L066 (A : Set ℝ) : (FSigma A ↔ ∃ f : ℕ → Set ℝ, (∀ n, IsClosed (f n)) ∧ A = ⋃ n, f n) ∧
    (IsGδ A ↔ ∃ f : ℕ → Set ℝ, (∀ n, IsOpen (f n)) ∧ A = ⋂ n, f n) := definition_3_5_1 A
abbrev SigmaDeltaDefinitions := @definition_P107L066

theorem theorem_P110L064 (ε : ℝ) (h : 0 < ε) : ∃ x ∈ Ioo (0:ℝ) 1,
    Icc 0 1 ⊆ Ioo (-ε) ε ∪ Ioo (x/2) 1 ∪ Ioo (1-ε) (1+ε) := by
  let x := min ε (1/2)
  have h1 : x ≤ ε := min_le_left _ _
  refine ⟨x,⟨lt_min h (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  rcases lt_or_ge y ε with h2|h2
  · exact Or.inl (Or.inl ⟨by linarith,h2⟩)
  rcases hy'.eq_or_lt with h3|h3
  · exact Or.inr ⟨by linarith,by linarith⟩
  exact Or.inl (Or.inr ⟨by linarith,h3⟩)
abbrev ThreeIntervalSubcover := @theorem_P110L064

theorem theorem_P111L051 (K : Set ℝ) (h : K = PositiveIntegers ∨ K = RationalPoints ∩ Icc 0 1 ∨ K = range SquaresPartial) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ K) ∧ ∀ x ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  have hn : ¬ IsCompact K := by
    rcases h with rfl|rfl|rfl
    · exact exercise_3_3_2_a
    · exact exercise_3_3_2_b
    · exact exercise_3_3_2_d
  rw [isCompact_iff_isSeqCompact,IsSeqCompact] at hn
  push Not at hn
  exact hn
abbrev BadSubsequences := @theorem_P111L051

theorem example_3_4_5_i : SeparatedParts (Ioo 1 2) (Ioo 2 5) ∧ ¬ SeparatedParts (Ioc 1 2) (Ioo 2 5) := by
  unfold SeparatedParts
  rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2),closure_Ioo (by norm_num : (2:ℝ) ≠ 5)]
  exact ⟨⟨disjoint_left.mpr fun _ h k => k.1.not_ge h.2,
    disjoint_left.mpr fun _ h k => h.2.not_ge k.1⟩,fun h =>
      disjoint_left.mp h.2 (show (2:ℝ) ∈ Ioc 1 2 by norm_num) (by norm_num)⟩
abbrev TouchingIntervals := @example_3_4_5_i

theorem example_3_4_5_ii : ¬ IsPreconnected RationalPoints := by
  intro h
  exact irrational_sqrt_two ((theorem_3_4_7 _).mp h 0 ⟨0,by simp⟩ 2 ⟨2,by simp⟩ _
    (by positivity) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]))
abbrev RationalSquareRootSeparation := @example_3_4_5_ii

theorem definition_P118L012 (E : Set ℝ) : IsTotallyDisconnected E ↔ ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
    ∃ A B : Set ℝ, SeparatedParts A B ∧ x ∈ A ∧ y ∈ B ∧ E = A ∪ B := by
  have gap (h : IsTotallyDisconnected E) (x y : ℝ) (hx : x ∈ E) (hy : y ∈ E) (hlt : x < y) :
      ∃ A B : Set ℝ, SeparatedParts A B ∧ x ∈ A ∧ y ∈ B ∧ E = A ∪ B := by
    obtain ⟨z,hz,h1,h2⟩ := isTotallyDisconnected_iff_lt.mp h x hx y hy hlt
    refine ⟨E ∩ Iio z,E ∩ Ioi z,exercise_3_4_5 _ _ _ _ isOpen_Iio isOpen_Ioi
      inter_subset_right inter_subset_right (disjoint_left.mpr fun t a b => lt_asymm (show t < z from a) (show z < t from b)),
      ⟨hx,h1⟩,⟨hy,h2⟩,?_⟩
    ext t
    simp only [mem_union,mem_inter_iff,mem_Iio,mem_Ioi]
    grind
  constructor
  · intro h x hx y hy hn
    rcases hn.lt_or_gt with hl|hl
    · exact gap h x y hx hy hl
    obtain ⟨A,B,hs,ha,hb,he⟩ := gap h y x hy hx hl
    exact ⟨B,A,⟨hs.2.symm,hs.1.symm⟩,hb,ha,he.trans (union_comm _ _)⟩
  · intro h D hd hp x hx y hy
    by_contra hn
    obtain ⟨A,B,hs,ha,hb,he⟩ := h x (hd hx) y (hd hy) hn
    apply (definition_3_4_4 D).mp hp
    refine ⟨D ∩ A,D ∩ B,⟨x,hx,ha⟩,⟨y,hy,hb⟩,?_,
      hs.1.mono (closure_mono inter_subset_right) inter_subset_right,
      hs.2.mono inter_subset_right (closure_mono inter_subset_right)⟩
    rw [← inter_union_distrib_left,← he,inter_eq_self_of_subset_left hd]
abbrev SeparatedPartitionsByGaps := @definition_P118L012

theorem theorem_P118L041 (U : Set ℝ) (h : IsOpen U) : ∃ S : Set (ℚ × ℚ), S.Countable ∧
    U = ⋃ p ∈ S, Ioo (p.1:ℝ) (p.2:ℝ) := by
  let S := {p : ℚ × ℚ | Ioo (p.1:ℝ) (p.2:ℝ) ⊆ U}
  refine ⟨S,to_countable S,Subset.antisymm ?_ (iUnion₂_subset fun p hp => hp)⟩
  intro x hx
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hx)
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn ha
  obtain ⟨r,hxr,hr⟩ := exists_rat_btwn hb
  exact mem_iUnion₂.mpr ⟨(q,r),(Ioo_subset_Ioo hq.le hr.le).trans hs,hqx,hxr⟩
abbrev CountableIntervalBasis := @theorem_P118L041

theorem theorem_P121L033 : CompleteSpace ℝ ∧ ¬ CompleteSpace ℚ := by
  refine ⟨inferInstance,fun h => ?_⟩
  have hi : Isometry ((↑) : ℚ → ℝ) := Isometry.of_dist_eq Rat.dist_cast
  exact exercise_3_2_3_a.2 hi.isClosedEmbedding.isClosed_range
abbrev RealAndRationalCompleteness := @theorem_P121L033

end Abbott.UnderstandingAnalysis.Chapter03
