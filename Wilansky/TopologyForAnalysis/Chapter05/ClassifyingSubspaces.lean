import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Wilansky.TopologyForAnalysis.Chapter01.Conventions
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Filter OnePoint Chapter01 Chapter04

theorem problem_5_1_3 : Homeomorphic (Ioo (0 : ℚ) 1) ℚ := by
  letI : Nonempty (Ioo (0 : ℚ) 1) := ⟨⟨1/2,by norm_num,by norm_num⟩⟩
  obtain ⟨change⟩ := Order.iso_of_countable_dense (Ioo (0 : ℚ) 1) ℚ
  exact ⟨change.toHomeomorph⟩
abbrev RationalIntervalIsRationalLine := problem_5_1_3

private theorem sequenceEmbedding {X : Type*} [TopologicalSpace X] [T2Space X]
    {points : OnePoint ℕ → X} (distinct : Function.Injective points)
    (limit : Tendsto (fun n : ℕ => points n) atTop (𝓝 (points ∞))) :
    IsEmbedding points :=
  (((continuous_iff_from_nat points).2 limit).isClosedEmbedding distinct).toIsEmbedding

theorem problem_5_1_4 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (x : OnePoint ℕ → X) (y : OnePoint ℕ → Y)
    (distinctX : Function.Injective x) (distinctY : Function.Injective y)
    (limitX : Tendsto (fun n : ℕ => x n) atTop (𝓝 (x ∞)))
    (limitY : Tendsto (fun n : ℕ => y n) atTop (𝓝 (y ∞))) :
    ∃ change : range x ≃ₜ range y, ∀ n, (change ⟨x n,mem_range_self n⟩).val = y n := by
  let first := sequenceEmbedding distinctX limitX
  let second := sequenceEmbedding distinctY limitY
  refine ⟨first.toHomeomorph.symm.trans second.toHomeomorph, fun n => ?_⟩
  simp
abbrev MatchConvergentSequenceTerms := @problem_5_1_4

theorem problem_5_1_107 :
    @T1Space (OnePoint ℕ) .cofinite ∧ T1Space (OnePoint ℕ) ∧
    Function.Injective ((↑) : ℕ → OnePoint ℕ) ∧ (∀ n : ℕ, (n : OnePoint ℕ) ≠ ∞) ∧
    Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) ∧
    Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (@nhds _ .cofinite ∞) ∧
    ¬ @Homeomorphic (OnePoint ℕ) (OnePoint ℕ) inferInstance .cofinite := by
  refine ⟨p067_l08 _,inferInstance,coe_injective,coe_ne_infty,
    (continuous_iff_from_nat id).1 continuous_id,?_,?_⟩
  · rw [← Nat.cofinite_eq_atTop]
    intro U member
    obtain ⟨V,subset,opened,contains⟩ := @mem_nhds_iff _ .cofinite _ _ |>.1 member
    apply Filter.mem_of_superset _ (preimage_mono subset)
    exact (opened ⟨∞,contains⟩).preimage OnePoint.coe_injective.injOn
  · rintro ⟨change⟩
    letI : Infinite (OnePoint ℕ) := Infinite.of_injective _ OnePoint.coe_injective
    exact p067_l26 (OnePoint ℕ) (@p085_l21_hausdorff (OnePoint ℕ) (OnePoint ℕ)
      inferInstance .cofinite change inferInstance)
abbrev ClosedPointsInsufficientForSequenceMatching := problem_5_1_107

theorem p087_l47 {map : ℝ → ℝ} (regular : Continuous map) (distinct : Function.Injective map) :
    StrictMono map ∨ StrictAnti map := regular.strictMono_of_inj distinct
abbrev ContinuousRealInjectionsStrictlyMonotone := @p087_l47

theorem problem_5_1_101 : ¬ Homeomorphic ℝ (Ioc (0 : ℝ) 1) := by
  rintro ⟨change⟩
  let top : Ioc (0 : ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩
  obtain ⟨x,attained⟩ := change.surjective top
  rcases change.continuous.strictMono_of_inj change.injective with increasing | decreasing
  · have larger := increasing (show x < x + 1 by linarith)
    rw [attained] at larger
    exact larger.not_ge (change _).property.2
  · have larger := decreasing (show x - 1 < x by linarith)
    rw [attained] at larger
    exact larger.not_ge (change _).property.2
abbrev LineNotHalfOpenInterval := problem_5_1_101

theorem problem_5_1_105_a : ∃ map : ℚ → IrrationalNumbers, IsEmbedding map := by
  obtain ⟨offset,irrational⟩ := dense_irrational.nonempty
  have avoids (q : ℚ) : offset + q ∈ IrrationalNumbers := by
    rintro ⟨r,equal⟩
    apply irrational
    exact ⟨r - q,by rw [Rat.cast_sub,equal]; ring⟩
  exact ⟨_,((Homeomorph.addLeft offset).isEmbedding.comp
    Rat.isEmbedding_coe_real).codRestrict IrrationalNumbers avoids⟩
abbrev TranslateRationalsIntoIrrationals := problem_5_1_105_a

theorem problem_5_1_105_b : ¬ Homeomorphic ℚ IrrationalNumbers := by
  rintro ⟨change⟩
  have small : IrrationalNumbers.Countable := by
    rw [← Set.countable_coe_iff]
    exact change.surjective.countable
  apply Set.not_countable_univ (α := ℝ)
  exact (small.union (countable_range ((↑) : ℚ → ℝ))).mono fun x _ => em (Irrational x)
    |>.imp_right not_not.mp
abbrev IrrationalsNotRationalLine := problem_5_1_105_b

theorem problem_5_1_106 :
    (∃ first : ℝ → Ioc (0 : ℝ) 1, IsEmbedding first) ∧
    (∃ second : Ioc (0 : ℝ) 1 → ℝ, IsEmbedding second) ∧
    ¬ Homeomorphic ℝ (Ioc (0 : ℝ) 1) :=
  ⟨⟨_,(IsEmbedding.inclusion (show Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)).comp
    unitChart.isEmbedding⟩, ⟨_,IsEmbedding.subtypeVal⟩,problem_5_1_101⟩
abbrev MutualEmbeddingsWithoutHomeomorphism := problem_5_1_106

theorem problem_5_1_204 {S : Set ℝ} (closed : IsClosed S) : ¬ Homeomorphic S ℚ := by
  rintro ⟨change⟩
  letI : CompleteSpace S := closed.completeSpace_coe
  letI : BaireSpace ℚ := change.isOpenQuotientMap.baireSpace
  have dense := dense_iInter_of_isOpen (f := fun q : ℚ => ({q} : Set ℚ)ᶜ)
    (fun _ => isOpen_compl_singleton) (fun q => dense_compl_singleton q)
  obtain ⟨point,all⟩ := dense.nonempty
  exact mem_iInter.1 all point rfl
abbrev NoClosedRationalCopy := @problem_5_1_204

end Wilansky.TopologyForAnalysis.Chapter05
