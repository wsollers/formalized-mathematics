import OSearcoid.MetricSpaces.Chapter08.Maps
import OSearcoid.MetricSpaces.Chapter07.Uniform
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter04 Chapter06 Chapter07
open scoped Topology

def definition_8_9_1 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  {f : BMap X Y | Continuous f.val}
abbrev ContinuousPart := definition_8_9_1

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p159_l13 [Nonempty X] (f g : ContinuousPart X Y) :
    dist f g = ⨆ x, dist (g.val.val x) (f.val.val x) :=
  dist_comm f g
abbrev SupremumMetricOnTheContinuousSubspace := @p159_l13

def p159_l18 (X K : Type*) [MetricSpace X] [NormedField K] : Subalgebra K (X → K) where
  carrier := {f | f ∈ example_7_4_3_algebra X K ∧ Continuous f}
  add_mem' := fun {f g} hf hg => ⟨(example_7_4_3_algebra X K).add_mem hf.1 hg.1,
    hf.2.add hg.2⟩
  mul_mem' := fun {f g} hf hg => ⟨(example_7_4_3_algebra X K).mul_mem hf.1 hg.1,
    hf.2.mul hg.2⟩
  algebraMap_mem' := fun c => ⟨(example_7_4_3_algebra X K).algebraMap_mem c, continuous_const⟩
abbrev BoundedContinuousScalarSubalgebra := p159_l18

theorem p159_l21 (X : Type*) [MetricSpace X] :
    p159_l18 X ℝ ≤ example_7_4_3_algebra X ℝ ∧
    p159_l18 X ℂ ≤ example_7_4_3_algebra X ℂ :=
  ⟨fun _ member => member.1, fun _ member => member.1⟩
abbrev BothScalarSubalgebrasLieInTheBoundedAlgebras := p159_l21

theorem theorem_8_9_2 [Nonempty X] {F : ℕ → X → Y} {g : X → Y}
    (continuous : ∀ n, Continuous (F n)) (uniform : UniformLimit F g) : Continuous g :=
  (note_7_7_7.mp uniform).2.continuous (Eventually.of_forall continuous).frequently
abbrev UniformLimitsOfContinuousMapsAreContinuous := @theorem_8_9_2

theorem p159_l34 (g f : X → Y) (x z : X) {ε : ℝ}
    (first : dist (g x) (f x) < ε/3) (middle : dist (f x) (f z) < ε/3)
    (last : dist (f z) (g z) < ε/3) : dist (g x) (g z) < ε := by
  linarith [dist_triangle (g x) (f x) (g z), dist_triangle (f x) (f z) (g z)]
abbrev ThreeApproximationErrorsControlLocalOscillation := @p159_l34

theorem corollary_8_9_3 [Nonempty X] : IsClosed (ContinuousPart X Y) := by
  apply isClosed_of_closure_subset
  intro g member
  obtain ⟨F, inside, limit⟩ := mem_closure_iff_seq_limit.mp member
  exact theorem_8_9_2 (fun n => inside n) ((note_7_7_7_bounded F g).mpr limit)
abbrev ContinuousPartIsClosedInAllBoundedFunctions := @corollary_8_9_3

theorem aside_8_9_4 (D : Type*) [Nonempty D] (space : MetricSpace D) :
    letI := space
    IsClosed (ContinuousPart D Y) ∧ (DiscreteTopology D → ContinuousPart D Y = univ) := by
  letI := space
  exact ⟨corollary_8_9_3, fun discrete => eq_univ_of_forall fun f =>
    @example_8_3_3 D Y space _ discrete f.val⟩
abbrev ChangingDomainMetricsAlwaysGivesClosedSubspaces := @aside_8_9_4

theorem p160_l15 :
    let usual : MetricSpace ℝ := inferInstance
    ∃ space : MetricSpace ℝ, @ContinuousPart ℝ ℝ usual usual ≠ @ContinuousPart ℝ ℝ space usual := by
  have bounded : BoundedFunction rationalMark := by
    rw [BoundedFunction, definition_7_4_1, p153_l12]
    exact ((finite_singleton _).insert _).isBounded
  let marked : BMap ℝ ℝ := ⟨rationalMark, bounded⟩
  refine ⟨(example_1_1_7 ℝ).toSpace, fun same => ?_⟩
  have belongs : marked ∈ ContinuousPart ℝ ℝ := by
    rw [same]
    exact continuous_def.mpr fun _ _ => ((example_4_3_6 ℝ).2.2 _).2
  exact question_8_4_2_real.2.2 belongs
abbrev ContinuousPartChangesWhenTheLineIsMadeDiscrete := p160_l15

end OSearcoid.MetricSpaces.Chapter08
