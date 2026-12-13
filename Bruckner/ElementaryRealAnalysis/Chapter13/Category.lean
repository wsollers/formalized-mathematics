import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.PNat
import Mathlib.Topology.Order.DenselyOrdered

/-! §13.13, PDF 928–936. In both occurrences on pp. 907 and 910 the
overbar belongs to `A`: it is the interior of the *closure* that is empty.
Sequence term `n` is the book's term `n + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric TopologicalSpace
open scoped Topology

variable {X : Type*} [MetricSpace X] {A B : Set X}

theorem p928_l23 (S : Set ℝ) :
    IsNowhereDense S ↔ ∀ a b : ℝ, a < b →
      ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ S ∩ Ioo c d = ∅ :=
  Chapter06.definition_6_3 S

abbrev RealIntervalFormOfMetricNowhereDensity := p928_l23

abbrev definition_13_104 (S : Set X) := IsNowhereDense S
abbrev MetricNowhereDense := @definition_13_104

theorem definition_13_104_iff (S : Set X) :
    IsNowhereDense S ↔ ∀ x : X, ∀ ε > 0, ∃ y : X, ∃ δ > 0,
      ball y δ ⊆ ball x ε ∧ S ∩ ball y δ = ∅ := by
  simpa only [inter_comm S] using p840_l07 S

abbrev MetricNowhereDensityByDisjointBalls := @definition_13_104_iff

theorem p929_l04 (S : Set X) :
    IsNowhereDense S ↔ ∀ x : X, ∀ r > 0, ¬ ball x r ⊆ closure S := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  simp only [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, not_exists, not_and]

abbrev DenseInNoOpenBall := @p929_l04

theorem exercise_13_13_6_a (S : Set X) :
    IsNowhereDense S ↔ interior (closure S) = ∅ := Iff.rfl

abbrev EmptyInteriorOfClosureCriterion := @exercise_13_13_6_a

theorem exercise_13_13_6_b (h : IsClosed A) :
    IsNowhereDense A ↔ Dense Aᶜ :=
  h.isNowhereDense_iff.trans interior_eq_empty_iff_dense_compl

abbrev ClosedNowhereDenseIffDenseComplement := @exercise_13_13_6_b

theorem p929_l05 (S : Set X) :
    (IsNowhereDense S ↔ interior (closure S) = ∅) ∧
      (IsClosed S → (IsNowhereDense S ↔ Dense Sᶜ)) :=
  ⟨exercise_13_13_6_a S, exercise_13_13_6_b⟩

abbrev ClosureAndClosedSetTestsForNowhereDensity := @p929_l05

theorem example_13_105 :
    IsNowhereDense ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' cantorSet) ∧
      Dense (Set.univ : Set cantorSet) ∧ ¬ IsNowhereDense (Set.univ : Set cantorSet) := by
  refine ⟨Chapter06.p385_l15.2.2.2.1, dense_univ, ?_⟩
  rw [IsNowhereDense, closure_univ, interior_univ]
  exact (show (Set.univ : Set cantorSet).Nonempty from
    ⟨⟨0, zero_mem_cantorSet⟩, mem_univ _⟩).ne_empty

abbrev CantorSetInTheUnitIntervalAndInItself := example_13_105

theorem exercise_13_13_1 (h : IsNowhereDense A) (hs : B ⊆ A) : IsNowhereDense B :=
  h.mono hs

abbrev MetricNowhereDensityPassesToSubsets := @exercise_13_13_1

theorem exercise_13_13_2 (h : IsNowhereDense A) : IsNowhereDense (closure A) :=
  h.closure

abbrev MetricNowhereDensityPassesToClosures := @exercise_13_13_2

theorem exercise_13_13_3 {ι : Type*} (I : Set ι) (hI : I.Finite) (s : ι → Set X)
    (hs : ∀ i ∈ I, IsNowhereDense (s i)) : IsNowhereDense (⋃ i ∈ I, s i) := by
  revert hs
  induction I, hI using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [biUnion_empty]
    exact isNowhereDense_empty
  | @insert i I _ _ ih =>
    intro h
    have ht := ih fun j hj => h j (mem_insert_of_mem i hj)
    unfold IsNowhereDense at ht
    rw [biUnion_insert, IsNowhereDense, closure_union,
      interior_union_isClosed_of_interior_empty isClosed_closure ht]
    exact h i (mem_insert i I)

abbrev MetricFiniteUnionOfNowhereDenseSets := @exercise_13_13_3

theorem note_374 :
    ({1} : Set ℕ).Finite ∧ ¬ IsNowhereDense ({1} : Set ℕ) := by
  rw [IsNowhereDense, closure_discrete, (isOpen_discrete _).interior_eq]
  exact ⟨finite_singleton _, (singleton_nonempty _).ne_empty⟩

abbrev AnIsolatedSingletonIsACounterexample := note_374

theorem exercise_13_13_4 : ¬ ∀ S : Set ℕ, S.Finite → IsNowhereDense S :=
  fun h => note_374.2 (h _ note_374.1)

abbrev FiniteSetsNeedNotBeNowhereDense := exercise_13_13_4

theorem note_375 (Y : Type*) [MetricSpace Y] :
    PerfectSpace Y ↔ ∀ x : Y, (𝓝[≠] x).NeBot :=
  perfectSpace_iff_forall_not_isolated

abbrev DenseInItselfMeansNoIsolatedPoints := note_375

theorem exercise_13_13_5 (Y : Type*) [MetricSpace Y] :
    (∀ S : Set Y, S.Finite → IsNowhereDense S) ↔ PerfectSpace Y := by
  rw [note_375]
  constructor
  · intro h x
    have hd := (exercise_13_13_6_b isClosed_singleton).mp (h _ (finite_singleton x))
    exact ⟨fun he => dense_compl_singleton_iff_not_open.mp hd
      ((isOpen_singleton_iff_punctured_nhds x).mpr he)⟩
  · intro h S hs
    have hu := exercise_13_13_3 S hs (fun y => {y}) (fun y _ => by
      letI := h y
      exact isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton y))
    rwa [biUnion_of_singleton] at hu

abbrev FiniteSetsNowhereDenseIffPerfectSpace := exercise_13_13_5

abbrev definition_13_109_1 (S : Set X) := IsMeagre S
abbrev MetricFirstCategory := @definition_13_109_1

abbrev definition_13_109_2 (S : Set X) := ¬ IsMeagre S
abbrev MetricSecondCategory := @definition_13_109_2

abbrev definition_13_109_3 (S : Set X) := S ∈ residual X
abbrev MetricResidualSet := @definition_13_109_3

theorem definition_13_109_1_iff (S : Set X) :
    IsMeagre S ↔ ∃ s : ℕ → Set X, (∀ n, IsNowhereDense (s n)) ∧ S = ⋃ n, s n := by
  constructor
  · intro h
    obtain ⟨U, hu, hc, hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    obtain ⟨s, he⟩ := (hc.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
    refine ⟨fun n => S ∩ s n, ?_, ?_⟩
    · intro n
      have hn : s n ∈ insert ∅ U := by rw [he]; exact mem_range_self n
      apply IsNowhereDense.mono inter_subset_right
      rcases mem_insert_iff.mp hn with h0 | hU
      · rw [h0]
        exact isNowhereDense_empty
      exact hu _ hU
    · ext x
      constructor
      · intro hx
        obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hs hx)
        have hm : t ∈ range s := by rw [← he]; exact mem_insert_of_mem _ ht
        obtain ⟨n, rfl⟩ := hm
        exact mem_iUnion.mpr ⟨n, hx, hxt⟩
      · intro hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact hn.1
  · rintro ⟨s, h, rfl⟩
    exact isMeagre_iUnion fun n => (h n).isMeagre

abbrev MetricFirstCategoryByExactUnion := @definition_13_109_1_iff

theorem definition_13_109_3_iff (S : Set X) :
    S ∈ residual X ↔ IsMeagre Sᶜ := by rw [IsMeagre, compl_compl]

abbrev ResidualSetsHaveFirstCategoryComplements := @definition_13_109_3_iff

theorem theorem_13_108 [CompleteSpace X] {ι : Type*} [Countable ι]
    {s : ι → Set X} (h : ∀ i, IsNowhereDense (s i)) : Dense (⋃ i, s i)ᶜ :=
  dense_of_mem_residual (isMeagre_iUnion fun i => (h i).isMeagre)

abbrev BaireCategoryTheoremInCompleteMetricSpaces := @theorem_13_108

theorem p928_l19 [CompleteSpace X] [Nonempty X] {s : ℕ → Set X}
    (h : ∀ n, IsNowhereDense (s n)) : (⋃ n, s n) ≠ univ := by
  intro he
  have hm : IsMeagre (⋃ n, s n) := isMeagre_iUnion fun n => (h n).isMeagre
  rw [he] at hm
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hm

abbrev NonemptyCompleteSpaceHasNoNowhereDenseCover := @p928_l19

theorem p933_l06 {s : ℕ → Set ℝ} (h : ∀ n, IsNowhereDense (s n)) :
    Dense (⋃ n, s n)ᶜ := theorem_13_108 h

abbrev RealLineInstanceOfBaireCategory := @p933_l06

theorem exercise_13_13_11 (h : IsMeagre A) (hs : B ⊆ A) : IsMeagre B := h.mono hs

abbrev MetricFirstCategoryPassesToSubsets := @exercise_13_13_11

theorem exercise_13_13_14 {ι : Type*} [Countable ι] (s : ι → Set X) :
    ((∀ i, IsMeagre (s i)) → IsMeagre (⋃ i, s i)) ∧
      ((∀ i, s i ∈ residual X) → (⋂ i, s i) ∈ residual X) :=
  ⟨isMeagre_iUnion, countable_iInter_mem.mpr⟩

abbrev CountableCategoryUnionAndResidualIntersection := @exercise_13_13_14

theorem exercise_13_13_15 (hd : Dense A) (hg : IsGδ A) : A ∈ residual X :=
  residual_of_dense_Gδ hg hd

abbrev MetricDenseGDeltaIsResidual := @exercise_13_13_15

theorem p934_l20 [BaireSpace X] (s : ℕ → Set X) :
    (A ∈ residual X → Dense A) ∧
      ((∀ n, s n ∈ residual X) → Dense (⋂ n, s n)) :=
  ⟨dense_of_mem_residual, fun h => dense_of_mem_residual ((exercise_13_13_14 s).2 h)⟩

abbrev ResidualSetsAndTheirIntersectionsAreDense := @p934_l20

theorem p934_l22 [BaireSpace X] (s : ℕ → Set X) :
    (IsMeagre A → Dense Aᶜ) ∧
      ((∀ n, IsMeagre (s n)) → Dense (⋃ n, s n)ᶜ) :=
  ⟨fun h => dense_of_mem_residual h,
    fun h => dense_of_mem_residual ((exercise_13_13_14 s).1 h)⟩

abbrev FirstCategorySetsAndUnionsHaveDenseComplements := @p934_l22

theorem exercise_13_13_13 [DiscreteTopology X] (S : Set X) :
    (IsNowhereDense S ↔ S = ∅) ∧ (IsMeagre S ↔ S = ∅) ∧
      (S ∈ residual X ↔ S = univ) := by
  have hn (U : Set X) : IsNowhereDense U ↔ U = ∅ := by
    rw [IsNowhereDense, closure_discrete, (isOpen_discrete _).interior_eq]
  have hm (U : Set X) : IsMeagre U ↔ U = ∅ := by
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := (definition_13_109_1_iff U).mp h
      simp [fun i => (hn (s i)).mp (hs i)]
    · rintro rfl
      exact IsMeagre.empty
  refine ⟨hn S, hm S, ?_⟩
  rw [definition_13_109_3_iff, hm, compl_empty_iff]

abbrev CategoryClassificationForDiscreteSpaces := @exercise_13_13_13

theorem example_13_110 :
    Dense (range ((↑) : ℚ → ℝ)) ∧
      (∀ q : ℚ, IsNowhereDense ({(q : ℝ)} : Set ℝ)) ∧
      range ((↑) : ℚ → ℝ) = (⋃ q : ℚ, {(q : ℝ)}) ∧
      IsMeagre (range ((↑) : ℚ → ℝ)) ∧ {x : ℝ | Irrational x} ∈ residual ℝ :=
  ⟨Rat.denseRange_cast, fun q => Chapter06.example_6_4_1 (finite_singleton _),
    (iUnion_singleton_eq_range _).symm, eventually_residual_irrational,
    eventually_residual_irrational⟩

abbrev DenseMeagreRationalsAndResidualIrrationals := example_13_110

theorem exercise_13_13_12 :
    IsMeagre (range ((↑) : ℚ → ℝ)) ∧ ¬ IsMeagre (closure (range ((↑) : ℚ → ℝ))) := by
  refine ⟨example_13_110.2.2.2.1, ?_⟩
  rw [example_13_110.1.closure_eq]
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty

abbrev ClosureCanDestroyFirstCategory := exercise_13_13_12

private theorem whole_meagre_of_countable [Countable X] (h : ∀ x : X, (𝓝[≠] x).NeBot) :
    IsMeagre (Set.univ : Set X) := by
  rw [← iUnion_of_singleton X]
  apply isMeagre_iUnion
  intro x
  letI := h x
  exact (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre

theorem exercise_13_13_17 (Y : Type*) [MetricSpace Y] [Nonempty Y] [CompleteSpace Y]
    (h : ∀ x : Y, (𝓝[≠] x).NeBot) : ¬ Countable Y := by
  intro hc
  letI := hc
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (whole_meagre_of_countable h)

abbrev NonemptyCompleteSpaceWithoutIsolatedPointsIsUncountable := exercise_13_13_17

theorem example_13_111 :
    ¬ CompleteSpace ℚ ∧ (∀ q : ℚ, IsNowhereDense ({q} : Set ℚ)) ∧
      (Set.univ : Set ℚ) = (⋃ q : ℚ, {q}) ∧ IsMeagre (Set.univ : Set ℚ) ∧
      (∅ : Set ℚ) ∈ residual ℚ := by
  have h : ∀ q : ℚ, (𝓝[≠] q).NeBot := fun _ => inferInstance
  have hm := whole_meagre_of_countable h
  refine ⟨?_, fun q => isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton q),
    (iUnion_of_singleton ℚ).symm, hm, ?_⟩
  · intro hc
    letI := hc
    exact exercise_13_13_17 ℚ h inferInstance
  · simpa only [IsMeagre, compl_univ] using hm

abbrev EmptyResidualSetInTheIncompleteRationals := example_13_111

theorem p934_l24 :
    ¬ CompleteSpace ℚ ∧ (∅ : Set ℚ) ∈ residual ℚ ∧ ¬ Dense (∅ : Set ℚ) :=
  ⟨example_13_111.1, example_13_111.2.2.2.2, fun h => not_nonempty_empty h.nonempty⟩

abbrev ResidualNeedNotMeanDenseWithoutCompleteness := p934_l24

theorem example_13_112 :
    IsMeagre (range (fun n : ℕ+ => (n : ℝ))) ∧
      (∀ n : ℕ+, IsNowhereDense ({(n : ℝ)} : Set ℝ)) ∧
      range (fun n : ℕ+ => (n : ℝ)) = (⋃ n : ℕ+, {(n : ℝ)}) ∧
      CompleteSpace ℕ+ ∧ ¬ IsMeagre (Set.univ : Set ℕ+) ∧
      (∀ n : ℕ+, ball n (1 / 2) = {n}) ∧
      (∀ S : Set ℕ+, (IsNowhereDense S ↔ S = ∅) ∧ (IsMeagre S ↔ S = ∅) ∧
        (S ∈ residual ℕ+ ↔ S = univ)) := by
  have hn (n : ℕ+) : IsNowhereDense ({(n : ℝ)} : Set ℝ) :=
    Chapter06.example_6_4_1 (finite_singleton _)
  refine ⟨?_, hn, (iUnion_singleton_eq_range _).symm, inferInstance,
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty, ?_, exercise_13_13_13⟩
  · rw [← iUnion_singleton_eq_range]
    exact isMeagre_iUnion fun n => (hn n).isMeagre
  · intro n
    ext m
    rw [mem_ball, mem_singleton_iff]
    constructor
    · intro hd
      by_contra h
      have hne : (m : ℕ) ≠ (n : ℕ) := fun he => h (Subtype.ext he)
      have hle : 1 ≤ dist m n := Nat.pairwise_one_le_dist hne
      linarith
    · rintro rfl
      norm_num

abbrev CountingNumbersInTheLineAndInTheirOwnMetric := example_13_112

theorem p934_l25 :
    IsMeagre (range (fun n : ℕ+ => (n : ℝ))) ∧ ¬ IsMeagre (Set.univ : Set ℕ+) :=
  ⟨example_13_112.1, example_13_112.2.2.2.2.1⟩

abbrev CategoryDependsOnTheAmbientSpace := p934_l25

end Bruckner.ElementaryRealAnalysis.Chapter13
