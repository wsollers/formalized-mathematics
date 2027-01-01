import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology TopologicalSpace Chapter05
variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] {S : Set M}

theorem p147_l43 (ε : ℝ) (positive : 0 < ε) :
    (∀ center : M, IsOpen (Metric.ball center ε)) ∧
      univ ⊆ ⋃ center : M, Metric.ball center ε :=
  ⟨fun _ => Metric.isOpen_ball, fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self positive⟩⟩
abbrev FixedRadiusOpenCover := @p147_l43

theorem p147_l46 : TotallyBounded S ↔
    ∀ ε > 0, ∃ centers : Set M, centers.Finite ∧ S ⊆ ⋃ y ∈ centers, Metric.ball y ε :=
  Metric.totallyBounded_iff
abbrev FiniteBallCovers := @p147_l46

theorem p147_l47 : TotallyBounded (univ : Set M) ↔
    ∀ ε > 0, ∃ centers : Set M, centers.Finite ∧ ∀ x, ∃ y ∈ centers, dist x y < ε := by
  simp [Metric.totallyBounded_iff, subset_def, Metric.mem_ball]
abbrev FiniteApproximationCriterion := @p147_l47

theorem p147_l49 [CompactSpace M] : TotallyBounded (univ : Set M) := isCompact_univ.totallyBounded
abbrev CompactTotallyBounded := @p147_l49

theorem p147_l56 (failure : ¬ TotallyBounded (univ : Set M)) :
    ∃ ε > 0, ∃ terms : ℕ → M, ∀ i j, i ≠ j → ε ≤ dist (terms i) (terms j) := by
  rw [p147_l47] at failure
  push Not at failure
  obtain ⟨ε, positive, misses⟩ := failure
  have chooseNext (used : Finset M) (_ : ∀ x ∈ used, True) :
      ∃ y, True ∧ ∀ x ∈ used, ε ≤ dist x y := by
    obtain ⟨y, far⟩ := misses used used.finite_toSet
    exact ⟨y, trivial, fun x member => by rw [dist_comm]; exact far x member⟩
  obtain ⟨terms, _, ordered⟩ := exists_seq_of_forall_finset_exists
    (fun _ : M => True) (fun x y => ε ≤ dist x y) chooseNext
  refine ⟨ε, positive, terms, fun i j different => ?_⟩
  rcases lt_or_gt_of_ne different with less | greater
  · exact ordered i j less
  · rw [dist_comm]; exact ordered j i greater
abbrev FailedCoverProducesSeparatedSequence := @p147_l56

theorem lemma_7_2_1 [CountablyCompactSpace M] : TotallyBounded (univ : Set M) := by
  by_contra failure
  obtain ⟨_, positive, terms, separated⟩ := p147_l56 failure
  exact problem_7_1_6 positive separated (theorem_7_1_2_ii.1 inferInstance terms)
abbrev CountablyCompactTotallyBounded := @lemma_7_2_1

theorem lemma_7_2_2 (finiteCovers : TotallyBounded (univ : Set M)) :
    SecondCountableTopology M ∧ SeparableSpace M ∧ LindelofSpace M := by
  letI := isSeparable_univ_iff.1 finiteCovers.isSeparable
  exact ⟨inferInstance, inferInstance, inferInstance⟩
abbrev TotallyBoundedCountability := @lemma_7_2_2

theorem theorem_7_2_1 : (CompactSpace M ↔ CountablyCompactSpace M) ∧
    (CountablyCompactSpace M ↔ SeqCompactSpace M) := by
  refine ⟨⟨fun _ => inferInstance, fun countable => ?_⟩, theorem_7_1_3.symm⟩
  letI := (lemma_7_2_2 (lemma_7_2_1 (M := M))).2.2
  exact theorem_5_4_1
abbrev SemimetricCompactnessEquivalences := @theorem_7_2_1

theorem problem_7_2_1 (finiteCovers : TotallyBounded (univ : Set M)) (S : Set M) :
    TotallyBounded (univ : Set S) := by
  apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).1
  exact finiteCovers.subset (subset_univ _)
abbrev TotallyBoundedSubspace := @problem_7_2_1

theorem problem_7_2_2 : ¬ TotallyBounded (univ : Set ℝ) :=
  fun covers => covers.isBounded.ediam_ne_top Metric.ediam_univ_of_noncompact
abbrev WholeLineNotTotallyBounded := problem_7_2_2

theorem problem_7_2_3 : TotallyBounded (Ioo (0 : ℝ) 1) :=
  isCompact_Icc.totallyBounded.subset Ioo_subset_Icc_self
abbrev OpenUnitIntervalTotallyBounded := problem_7_2_3

theorem problem_7_2_4 : Nonempty (ℝ ≃ₜ Ioo (0 : ℝ) 1) ∧
    TotallyBounded (univ : Set (Ioo (0 : ℝ) 1)) ∧ ¬ TotallyBounded (univ : Set ℝ) := by
  refine ⟨⟨unitChart⟩, ?_, problem_7_2_2⟩
  apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).1
  exact problem_7_2_3.subset (by rintro _ ⟨x, _, rfl⟩; exact x.property)
abbrev TotalBoundednessNotTopological := problem_7_2_4

theorem problem_7_2_5 : TotallyBounded (Ioo (0 : ℝ) 1) ∧
    ¬ IsCountablyCompact (Ioo (0 : ℝ) 1) := by
  refine ⟨problem_7_2_3, fun compact => ?_⟩
  have same := compact.isCompact.isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at same
  exact (show (0 : ℝ) ∉ Ioo 0 1 by simp) (same ▸ left_mem_Icc.2 zero_le_one)
abbrev TotalBoundednessDoesNotGiveCountableCompactness := problem_7_2_5

theorem problem_7_2_6_counterexample : IsCompact (∅ : Set ℝ) ∧ (0 : ℝ) ∉ (∅ : Set ℝ) ∧
    ¬ ∃ y ∈ (∅ : Set ℝ), IsMinOn (dist (0 : ℝ)) ∅ y := by simp
abbrev EmptyCompactSetHasNoNearestPoint := problem_7_2_6_counterexample

-- `S.Nonempty` added because of Errata Wilansky-032.
theorem problem_7_2_6_corrected (x : M) (compact : IsCompact S) (inhabited : S.Nonempty) :
    ∃ y ∈ S, IsMinOn (dist x) S y :=
  compact.exists_isMinOn inhabited (continuous_const.dist continuous_id).continuousOn
abbrev NearestPointOnNonemptyCompact := @problem_7_2_6_corrected

abbrev gappedLine := ↥(insert (0 : ℝ) (Ioi 1))

theorem problem_7_2_6_closed : ∃ (x : gappedLine) (S : Set gappedLine),
    IsClosed S ∧ S.Nonempty ∧ x ∉ S ∧ ¬ ∃ y ∈ S, IsMinOn (dist x) S y := by
  let x : gappedLine := ⟨0, Or.inl rfl⟩
  let S : Set gappedLine := {z | 1 ≤ z.val}
  refine ⟨x, S, isClosed_le continuous_const continuous_subtype_val,
    ⟨⟨2, Or.inr (by norm_num : (1:ℝ) < 2)⟩, by norm_num [S]⟩, by norm_num [x, S], ?_⟩
  rintro ⟨y, member, best⟩
  have above : 1 < y.val := y.property.resolve_left (by
    change 1 ≤ y.val at member; intro zero; linarith)
  let z : gappedLine := ⟨(1+y.val)/2, Or.inr (show 1 < (1+y.val)/2 by linarith)⟩
  have inequality : dist x y ≤ dist x z := best (show z ∈ S from
    (show 1 ≤ (1+y.val)/2 by linarith))
  simp only [x, z, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (show 0 < y.val by linarith), abs_of_pos (show 0 < (1+y.val)/2 by linarith)] at inequality
  linarith
abbrev ClosedRayWithoutNearestPoint := problem_7_2_6_closed

theorem problem_7_2_101_hint {f : M → N} (uniform : UniformContinuous f)
    (covers : TotallyBounded S) {ε : ℝ} (positive : 0 < ε) :
    ∃ pieces : Set (Set M), pieces.Finite ∧ S ⊆ ⋃₀ pieces ∧
      ∀ A ∈ pieces, Metric.ediam (f '' A) < ENNReal.ofReal ε := by
  obtain ⟨δ, radius, control⟩ := Metric.uniformContinuous_iff.1 uniform _ (half_pos positive)
  obtain ⟨centers, finite, covered⟩ := p147_l46.1 covers _ (half_pos radius)
  refine ⟨(fun center => Metric.ball center (δ/2)) '' centers, finite.image _, ?_, ?_⟩
  · simpa [sUnion_image] using covered
  rintro _ ⟨center, _, rfl⟩
  refine lt_of_le_of_lt (Metric.ediam_le_of_forall_dist_le ?_)
    ((ENNReal.ofReal_lt_ofReal_iff positive).2 (half_lt_self positive))
  rintro _ ⟨x, left, rfl⟩ _ ⟨y, right, rfl⟩
  rw [Metric.mem_ball] at left right
  exact (control (show dist x y < δ by linarith [dist_triangle_right x y center])).le
abbrev FiniteCoverWithSmallImageDiameters := @problem_7_2_101_hint

theorem problem_7_2_101_a {f : M → N} (uniform : UniformContinuous f)
    (covers : TotallyBounded S) : TotallyBounded (f '' S) := covers.image uniform
abbrev UniformImagesTotallyBounded := @problem_7_2_101_a

theorem problem_7_2_101_b : Continuous unitChart.symm ∧
    TotallyBounded (univ : Set (Ioo (0 : ℝ) 1)) ∧ ¬ TotallyBounded (unitChart.symm '' univ) :=
  ⟨unitChart.symm.continuous, problem_7_2_4.2.1, by
    rw [image_univ, unitChart.symm.surjective.range_eq]; exact problem_7_2_2⟩
abbrev ContinuousImageLosesTotalBoundedness := problem_7_2_101_b

theorem problem_7_2_102 (dense : Dense S) (covers : TotallyBounded S) :
    TotallyBounded (univ : Set M) := dense.closure_eq ▸ covers.closure
abbrev DenseFiniteApproximationsSuffice := @problem_7_2_102

end Wilansky.TopologyForAnalysis.Chapter07
