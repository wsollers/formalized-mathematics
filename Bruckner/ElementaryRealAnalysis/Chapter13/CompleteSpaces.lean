import Bruckner.ElementaryRealAnalysis.Chapter13.CompleteExamples
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Instances.Nat

/-! §13.8. Exercises on completeness of particular metrics, continuous
images, products and absolute closedness. For Sierpiński's metric the
label `m : ℕ` represents the positive integer `m + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter TopologicalSpace UniformSpace
open scoped Topology ENNReal

theorem exercise_13_8_10_b : CompleteSpace ↥cantorSet :=
  (theorem_13_64 _).mpr isClosed_cantorSet

abbrev CantorSetIsComplete := exercise_13_8_10_b

theorem exercise_13_8_10_c :
    CompleteSpace ↥(((↑) : ℕ → ℝ) '' Ici 1) :=
  (theorem_13_64 _).mpr
    (Nat.isClosedEmbedding_coe_real.isClosed_iff_image_isClosed.mp isClosed_Ici)

abbrev PositiveIntegersAreComplete := exercise_13_8_10_c

theorem exercise_13_8_12 (n : ℕ) : CompleteSpace (Chapter11.Rn n) := inferInstance

abbrev EuclideanSpacesAreComplete := exercise_13_8_12

def sierpinskiDist13 (m n : ℕ) : ℝ :=
  if m = n then 0 else 1 + 1 / ((m : ℝ) + n + 2)

private theorem sierpinskiLower13 (m n : ℕ) (hmn : m ≠ n) : 1 ≤ sierpinskiDist13 m n := by
  rw [sierpinskiDist13, if_neg hmn]
  exact le_add_of_nonneg_right (by positivity)

theorem exercise_13_8_14_a : MetricLaws sierpinskiDist13 := by
  have nn (m n : ℕ) : 0 ≤ sierpinskiDist13 m n := by
    unfold sierpinskiDist13
    split <;> positivity
  refine ⟨nn, ?_, ?_, ?_⟩
  · intro m n
    by_cases h : m = n
    · simp [sierpinskiDist13, h]
    · exact iff_of_false (zero_lt_one.trans_le (sierpinskiLower13 _ _ h)).ne' h
  · intro m n
    by_cases h : m = n
    · subst n
      rfl
    rw [sierpinskiDist13, sierpinskiDist13, if_neg h, if_neg (Ne.symm h),
      add_comm (m : ℝ) (n : ℝ)]
  · intro m n k
    by_cases h : m = n
    · rw [h, show sierpinskiDist13 n n = 0 by simp [sierpinskiDist13]]
      exact add_nonneg (nn _ _) (nn _ _)
    by_cases hm : m = k
    · subst k
      simp [sierpinskiDist13]
    by_cases hn : k = n
    · subst k
      simp [sierpinskiDist13]
    have hden : (1 : ℝ) ≤ (m : ℝ) + n + 2 := by
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfrac := one_div_le_one_div_of_le zero_lt_one hden
    rw [sierpinskiDist13, if_neg h]
    linarith [sierpinskiLower13 _ _ hm, sierpinskiLower13 _ _ hn]

abbrev SierpinskiDistanceSatisfiesMetricLaws := exercise_13_8_14_a

def sierpinskiMetric13 : MetricSpace ℕ := metricOfLaws exercise_13_8_14_a

theorem exercise_13_8_14_b (S : Set ℕ) :
    IsOpen[sierpinskiMetric13.toUniformSpace.toTopologicalSpace] S := by
  refine (@Metric.isOpen_iff ℕ sierpinskiMetric13.toPseudoMetricSpace S).mpr
    fun n hn => ⟨1, zero_lt_one, ?_⟩
  intro m hm
  change sierpinskiDist13 m n < 1 at hm
  by_cases h : m = n
  · exact h.symm ▸ hn
  · exact ((sierpinskiLower13 m n h).not_gt hm).elim

abbrev SierpinskiSubsetsAreOpen := exercise_13_8_14_b

theorem exercise_13_8_14_c : @CompleteSpace ℕ sierpinskiMetric13.toUniformSpace :=
  @separatedPointsComplete ℕ sierpinskiMetric13 sierpinskiLower13

abbrev SierpinskiMetricIsComplete := exercise_13_8_14_c

def sierpinskiRadius13 (n : ℕ) : ℝ := 1 + 1 / (2 * ((n : ℝ) + 1))

def sierpinskiBall13 (n : ℕ) : Set ℕ :=
  @Metric.closedBall ℕ sierpinskiMetric13.toPseudoMetricSpace n (sierpinskiRadius13 n)

theorem exercise_13_8_14_d (n : ℕ) : sierpinskiBall13 n = Ici n := by
  ext m
  change sierpinskiDist13 m n ≤ sierpinskiRadius13 n ↔ n ≤ m
  unfold sierpinskiDist13 sierpinskiRadius13
  by_cases h : m = n
  · rw [if_pos h, h]
    exact iff_of_true (by positivity) le_rfl
  rw [if_neg h, add_le_add_iff_left, one_div_le_one_div (by positivity) (by positivity)]
  constructor
  · intro hle
    exact_mod_cast (show (n : ℝ) ≤ m by linarith)
  · intro hle
    have : (n : ℝ) ≤ m := by exact_mod_cast hle
    linarith

abbrev SierpinskiClosedBallsAreTails := exercise_13_8_14_d

theorem exercise_13_8_14_e :
    Antitone sierpinskiBall13 ∧ (⋂ n, sierpinskiBall13 n) = ∅ := by
  simp_rw [show sierpinskiBall13 = fun n => Ici n from funext exercise_13_8_14_d]
  refine ⟨fun _ _ h => Ici_subset_Ici.mpr h, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro m hm
  exact (Nat.not_succ_le_self m) (mem_iInter.mp hm (m + 1))

abbrev DescendingClosedBallsWithEmptyIntersection := exercise_13_8_14_e

theorem exercise_13_8_14_f :
    (∀ n, 1 < sierpinskiRadius13 n) ∧ ¬ Tendsto sierpinskiRadius13 atTop (𝓝 0) := by
  have h (n : ℕ) : 1 < sierpinskiRadius13 n :=
    lt_add_of_pos_right _ (by positivity)
  exact ⟨h, fun ht => not_le.mpr zero_lt_one
    (ge_of_tendsto ht (Eventually.of_forall fun n => (h n).le))⟩

abbrev SierpinskiRadiiStayAboveOne := exercise_13_8_14_f

theorem p876_l21 :
    @CompleteSpace ℕ sierpinskiMetric13.toUniformSpace ∧
      Antitone sierpinskiBall13 ∧ (⋂ n, sierpinskiBall13 n) = ∅ ∧
      ¬ Tendsto sierpinskiRadius13 atTop (𝓝 0) :=
  ⟨exercise_13_8_14_c, exercise_13_8_14_e.1, exercise_13_8_14_e.2, exercise_13_8_14_f.2⟩

abbrev DroppingTheShrinkingRadiusHypothesisFails := p876_l21

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_13_8_16_a [SeparableSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : SeparableSpace Y :=
  hs.denseRange.separableSpace hf

abbrev ContinuousSurjectionsPreserveSeparability := @exercise_13_8_16_a

theorem note_346 :
    Nonempty (ℝ ≃ₜ Ioo (-1 : ℝ) 1) ∧ CompleteSpace ℝ ∧
      ¬ CompleteSpace ↥(Ioo (-1 : ℝ) 1) :=
  ⟨⟨(orderIsoIooNegOneOne ℝ).toHomeomorph⟩, inferInstance,
    incompleteOpenInterval13 (by norm_num)⟩

abbrev RealLineAndOpenIntervalDifferInCompleteness := note_346

theorem exercise_13_8_16_b :
    ∃ f : ℝ → Ioo (-1 : ℝ) 1, Continuous f ∧ Function.Surjective f ∧
      CompleteSpace ℝ ∧ ¬ CompleteSpace ↥(Ioo (-1 : ℝ) 1) := by
  obtain ⟨e⟩ := note_346.1
  exact ⟨e, e.continuous, e.surjective, note_346.2⟩

abbrev ContinuousSurjectionsNeedNotPreserveCompleteness := exercise_13_8_16_b

theorem exercise_13_8_16_c :
    (∀ e : X ≃ₜ Y, SeparableSpace X ↔ SeparableSpace Y) ∧
      (∃ _e : ℝ ≃ₜ Ioo (-1 : ℝ) 1, CompleteSpace ℝ ∧
        ¬ CompleteSpace ↥(Ioo (-1 : ℝ) 1)) := by
  obtain ⟨e⟩ := note_346.1
  refine ⟨fun g => ?_, e, note_346.2⟩
  exact ⟨fun _ => exercise_13_8_16_a g.continuous g.surjective,
    fun _ => exercise_13_8_16_a g.symm.continuous g.symm.surjective⟩

abbrev SeparabilityButNotCompletenessIsTopological := @exercise_13_8_16_c

theorem exercise_13_8_16_d {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f) :
    (SeparableSpace X → SeparableSpace Y) ∧ (CompleteSpace X ↔ CompleteSpace Y) :=
  ⟨fun _ => exercise_13_8_16_a hf.continuous hs, hf.isUniformInducing.completeSpace_congr hs⟩

abbrev OntoIsometriesPreserveBothProperties := @exercise_13_8_16_d

theorem exercise_13_8_17 (A B : Type*) [MetricSpace A] [MetricSpace B]
    [CompleteSpace A] [CompleteSpace B] :
    CompleteSpace (WithLp 1 (A × B)) ∧
    ∀ u v : WithLp 1 (A × B), dist u v = dist u.fst v.fst + dist u.snd v.snd := by
  refine ⟨inferInstance, fun u v => ?_⟩
  rw [WithLp.prod_dist_eq_add (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

abbrev CompleteSpacesHaveCompleteSumMetricProduct := exercise_13_8_17

universe u

def p880_l15 (A : Type u) [MetricSpace A] : Prop :=
  ∀ (B : Type u) [MetricSpace B] (f : A → B), Isometry f → IsClosed (range f)

abbrev AbsolutelyClosed := p880_l15

theorem note_347 (A : Type u) [MetricSpace A] :
    CompleteSpace A ↔ IsClosed (range ((↑) : A → Completion A)) := by
  have hi : Isometry ((↑) : A → Completion A) := (theorem_13_66.{u, u} A).1.2.1
  exact hi.isometryEquivOnRange.completeSpace_iff.trans (theorem_13_64 _)

abbrev ClosedInCanonicalCompletionSuffices := note_347

theorem exercise_13_8_18 (A : Type u) [MetricSpace A] : AbsolutelyClosed A ↔ CompleteSpace A :=
  ⟨fun h => (note_347 A).mpr (h (Completion A) _ Completion.coe_isometry),
    fun _ _ _ _ hi => hi.isClosedEmbedding.isClosed_range⟩

abbrev AbsolutelyClosedIffComplete := exercise_13_8_18

end Bruckner.ElementaryRealAnalysis.Chapter13
