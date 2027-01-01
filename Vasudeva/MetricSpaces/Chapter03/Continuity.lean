import Vasudeva.MetricSpaces.Chapter00.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Metric Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {A : Set X} {a : X} {f : X → Y}

-- 110:28-111:2 Relative continuity at a point and throughout a domain.
theorem definition_3_1_1 (f : X → Y) (A : Set X) (a : X) :
    (ContinuousWithinAt f A a ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ ⦃x⦄, x ∈ A → dist x a < δ → dist (f x) (f a) < ε) ∧
    (ContinuousOn f A ↔ ∀ x ∈ A, ContinuousWithinAt f A x) :=
  ⟨Metric.tendsto_nhdsWithin_nhds, Iff.rfl⟩
abbrev RelativeContinuity := @definition_3_1_1

-- 111:3-6 Smaller positive radii work for the same tolerance.
theorem remark_3_1_2_i {ε δ radius : ℝ}
    (works : ∀ x ∈ A, dist x a < δ → dist (f x) (f a) < ε)
    (_positive : 0 < radius) (smaller : radius < δ) :
    ∀ x ∈ A, dist x a < radius → dist (f x) (f a) < ε :=
  fun x member close => works x member (close.trans smaller)
abbrev ShrinkToleranceRadius := @remark_3_1_2_i

-- 111:7-13 Continuity at an isolated point needs no regularity.
theorem remark_3_1_2_ii (f : X → Y) (isolated : ¬AccPt a (𝓟 A)) :
    ContinuousWithinAt f A a := continuousWithinAt_of_not_accPt isolated
abbrev IsolatedContinuity := @remark_3_1_2_ii

lemma sequenceCriterion (f : X → Y) (A : Set X) (a : X) (b : Y) :
    Tendsto f (𝓝[A] a) (𝓝 b) ↔ ∀ path : ℕ → X,
      (∀ n, path n ∈ A) → Tendsto path atTop (𝓝 a) → Tendsto (f ∘ path) atTop (𝓝 b) := by
  constructor
  · intro limit path inside tends
    exact limit.comp (tendsto_nhdsWithin_iff.mpr ⟨tends, Eventually.of_forall inside⟩)
  intro preserves
  apply tendsto_iff_seq_tendsto.mpr
  intro path tends
  obtain ⟨limit, inside⟩ := tendsto_nhdsWithin_iff.mp tends
  obtain ⟨start, tail⟩ := eventually_atTop.mp inside
  apply (tendsto_add_atTop_iff_nat start).mp
  exact preserves (fun n => path (n + start)) (fun n => tail _ (Nat.le_add_left _ _))
    (limit.comp (tendsto_add_atTop_nat start))

-- 111:14-40 Test continuity with sequences entirely inside the domain.
theorem theorem_3_1_3 (f : X → Y) (member : a ∈ A) :
    ContinuousWithinAt f A a ↔ ∀ path : ℕ → X, (∀ n, path n ∈ A) →
      Tendsto path atTop (𝓝 a) → Tendsto (f ∘ path) atTop (𝓝 (f a)) :=
  sequenceCriterion f A a (f a)
abbrev SequentialContinuity := @theorem_3_1_3

-- 111:41-44 Deleted relative limit in distance form.
theorem definition_3_1_4 (f : X → Y) (point : AccPt a (𝓟 A)) (b : Y) :
    Tendsto f (𝓝[A \ {a}] a) (𝓝 b) ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ A, 0 < dist x a → dist x a < δ → dist (f x) b < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_sdiff, mem_singleton_iff, dist_pos, and_imp]
abbrev MetricDeletedLimit := @definition_3_1_4

-- 112:1-2 The limiting point may be omitted or assigned a different value.
theorem p112_l01 : ∃ f : ℝ → ℝ, Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ f 0 ≠ 0 := by
  refine ⟨fun x => if x = 0 then 1 else 0, tendsto_const_nhds.congr' ?_, by simp⟩
  filter_upwards [self_mem_nhdsWithin] with x different using (if_neg different).symm
abbrev ChangedCentralValue := p112_l01

-- 112:3-13 Test deleted limits on sequences avoiding the center.
theorem proposition_3_1_5 (f : X → Y) (point : AccPt a (𝓟 A)) (b : Y) :
    Tendsto f (𝓝[A \ {a}] a) (𝓝 b) ↔ ∀ path : ℕ → X,
      (∀ n, path n ∈ A ∧ path n ≠ a) → Tendsto path atTop (𝓝 a) →
        Tendsto (f ∘ path) atTop (𝓝 b) :=
  sequenceCriterion f (A \ {a}) a b
abbrev SequentialDeletedLimit := @proposition_3_1_5

-- 112:14-15 Direct and inverse image inclusions are adjoint.
theorem lemma_3_1_6 (f : X → Y) (A : Set X) (B : Set Y) :
    f '' A ⊆ B ↔ A ⊆ f ⁻¹' B := image_subset_iff
abbrev ImageAdjunction := @lemma_3_1_6

-- 112:18-21 Recover continuity from the deleted value, including isolated points.
theorem proposition_3_1_7 (f : X → Y) (member : a ∈ A) :
    (ContinuousWithinAt f A a ↔ Tendsto f (𝓝[A \ {a}] a) (𝓝 (f a))) ∧
      (¬AccPt a (𝓟 A) → ContinuousWithinAt f A a) :=
  ⟨continuousWithinAt_sdiff_self.symm, remark_3_1_2_ii f⟩
abbrev DeletedContinuity := @proposition_3_1_7

-- 112:24-113:5 Each inverse image of a centered ball contains a centered ball.
theorem proposition_3_1_8 (f : X → Y) (a : X) :
    ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ball a δ ⊆ f ⁻¹' ball (f a) ε :=
  Metric.continuousAt_iff
abbrev BallContinuity := @proposition_3_1_8

-- 113:6-22 Open preimages characterize continuity.
theorem theorem_3_1_9 (f : X → Y) :
    Continuous f ↔ ∀ B, IsOpen B → IsOpen (f ⁻¹' B) := continuous_def
abbrev OpenPreimages := @theorem_3_1_9

-- 113:23-34 Closed preimages characterize continuity.
theorem theorem_3_1_10 (f : X → Y) :
    Continuous f ↔ ∀ B, IsClosed B → IsClosed (f ⁻¹' B) := continuous_iff_isClosed
abbrev ClosedPreimages := @theorem_3_1_10

-- 114:4-11 Composition preserves continuity.
theorem theorem_3_1_11 {g : Y → Z} (first : Continuous f) (second : Continuous g) :
    Continuous (g ∘ f) := second.comp first
abbrev ContinuousComposition := @theorem_3_1_11

-- 114:12-27 Closure tests in both directions.
theorem theorem_3_1_12 (f : X → Y) :
    (Continuous f ↔ ∀ B, closure (f ⁻¹' B) ⊆ f ⁻¹' closure B) ∧
    (Continuous f ↔ ∀ A, f '' closure A ⊆ closure (f '' A)) := by
  refine ⟨⟨fun regular B => closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage regular), ?_⟩, continuous_iff_image_closure_subset_closure_image⟩
  intro pullback
  exact continuous_iff_isClosed.mpr fun B closed => isClosed_of_closure_subset
    (by simpa [closed.closure_eq] using pullback B)
abbrev ClosureContinuityTests := @theorem_3_1_12

-- 114:21-21 A reciprocal sequence misses zero in the closure of its range.
theorem p114_l21_counterexample :
    ∃ g : ℕ → ℝ, Continuous g ∧ closure (g '' (univ : Set ℕ)) ≠
      g '' (g ⁻¹' closure (g '' (univ : Set ℕ))) := by
  let g : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have limit : Tendsto g atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have zero : (0 : ℝ) ∈ closure (g '' univ) :=
    mem_closure_of_tendsto limit (Eventually.of_forall fun n => mem_image_of_mem _ (mem_univ n))
  refine ⟨g, continuous_of_discreteTopology, fun equality => ?_⟩
  rw [equality] at zero
  obtain ⟨n, _, vanishes⟩ := zero
  exact (show 0 < g n by unfold g; positivity).ne' vanishes
abbrev RangeNeedNotContainClosure := p114_l21_counterexample

-- 114:21-21 The inverse image argument needs only inclusion.
-- Only an inclusion, because of Errata Vasudeva-025.
theorem p114_l21_corrected (f : X → Y) (B : Set Y) :
    f '' (f ⁻¹' closure B) ⊆ closure B := image_preimage_subset _ _
abbrev PullbackClosureInclusion := @p114_l21_corrected

end Vasudeva.MetricSpaces.Chapter03
