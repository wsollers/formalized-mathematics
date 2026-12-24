import Wilansky.TopologyForAnalysis.Chapter12.GroupStructures
import Wilansky.TopologyForAnalysis.Chapter02.Semimetrics
import Mathlib.Topology.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Chapter02
variable {G : Type*} [Group G] {p : G → ℝ} {d : G → G → ℝ}

structure LengthLaws (p : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  unit : p 1 = 0
  inverse : ∀ x, p x⁻¹ = p x
  triangle : ∀ x y, p (x*y) ≤ p x + p y

structure p258_l41 (p : G → ℝ) : Prop extends LengthLaws p where
  conjugate : ∀ a : G, ∀ u : ℕ → G, Tendsto (fun n => p (u n)) atTop (𝓝 0) →
    Tendsto (fun n => p (a * u n * a⁻¹)) atTop (𝓝 0)
abbrev AbsoluteValueFunction := @p258_l41 -- 258:38-45

theorem p258_l43 {A : Type*} [CommGroup A] {q : A → ℝ} (length : LengthLaws q) :
    AbsoluteValueFunction q :=
  ⟨length, fun a u limit => by simpa [mul_right_comm] using limit⟩
abbrev AbelianLengthsNeedNoConjugationTest := @p258_l43 -- 258:43

def p258_l45 (p : G → ℝ) (x y : G) := p (x⁻¹*y)
abbrev LeftDistance := @p258_l45 -- 258:45
def problem_12_1_7_distance (p : G → ℝ) (x y : G) := p (x*y⁻¹)
abbrev RightDistance := @problem_12_1_7_distance -- 267:60-61

theorem example_12_1_1 (length : LengthLaws p) : IsSemimetric (LeftDistance p) where
  nonnegative _ _ := length.nonneg _
  symmetric x y := by simpa [LeftDistance,p258_l45] using (length.inverse (x⁻¹*y)).symm
  diagonal x := by simp [LeftDistance,p258_l45,length.unit]
  triangle x y z := by
    simpa [LeftDistance,p258_l45,mul_assoc] using length.triangle (x⁻¹*y) (y⁻¹*z)
abbrev LengthGivesSemimetric := @example_12_1_1 -- 258:45-54

theorem p258_l56 (length : AbsoluteValueFunction p) :
    letI := asSpace (example_12_1_1 length.toLengthLaws)
    Continuous (Inv.inv : G → G) := by
  letI := asSpace (example_12_1_1 length.toLengthLaws)
  apply SeqContinuous.continuous
  intro u x limit
  have small := tendsto_iff_dist_tendsto_zero.mp limit
  change Tendsto (fun n => p ((u n)⁻¹*x)) atTop (𝓝 0) at small
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun n => p (((u n)⁻¹)⁻¹ * x⁻¹)) atTop (𝓝 0)
  have reversed : Tendsto (fun n => p (x⁻¹*u n)) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n => p (((u n)⁻¹*x)⁻¹)) atTop (𝓝 0) from
      by simpa only [length.inverse] using small)
  simpa using length.conjugate x (fun n => x⁻¹*u n) reversed
abbrev LengthTopologyContinuousInverse := @p258_l56 -- 258:54-259:4

theorem p259_l04 (length : AbsoluteValueFunction p) :
    letI := asSpace (example_12_1_1 length.toLengthLaws)
    IsTopologicalGroup G := by
  letI := asSpace (example_12_1_1 length.toLengthLaws)
  refine { continuous_inv := p258_l56 length, continuous_mul := ?_ }
  apply SeqContinuous.continuous
  rintro u ⟨x,y⟩ limit
  have first := tendsto_iff_dist_tendsto_zero.mp limit.fst_nhds
  have second := tendsto_iff_dist_tendsto_zero.mp limit.snd_nhds
  change Tendsto (fun n => p ((u n).1⁻¹*x)) atTop (𝓝 0) at first
  change Tendsto (fun n => p ((u n).2⁻¹*y)) atTop (𝓝 0) at second
  have changeFrame := length.conjugate y⁻¹ (fun n => (u n).1⁻¹*x) first
  have upper := second.add changeFrame
  rw [zero_add] at upper
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => ?_)
  change p (((u n).1 * (u n).2)⁻¹ * (x*y)) ≤ _
  simpa [mul_assoc] using length.triangle ((u n).2⁻¹*y) (y⁻¹*((u n).1⁻¹*x)*y⁻¹⁻¹)
abbrev LengthTopologyGroupLaw := @p259_l04 -- 259:4-13

def p259_l17 (d : G → G → ℝ) := ∀ a x y, d (a*x) (a*y) = d x y
abbrev LeftInvariant := @p259_l17 -- 259:14-17
def p259_l18 (d : G → G → ℝ) := ∀ a x y, d (x*a) (y*a) = d x y
abbrev RightInvariant := @p259_l18 -- 259:17-18
def p259_l19 (d : G → G → ℝ) := LeftInvariant d ∧ RightInvariant d
abbrev BiInvariant := @p259_l19 -- 259:18-19

theorem example_12_1_2 (p : G → ℝ) : LeftInvariant (LeftDistance p) := by
  intro a x y
  simp [LeftDistance,p258_l45,mul_assoc]
abbrev LengthDistanceLeftInvariant := @example_12_1_2 -- 259:19-21

theorem p259_l26 (left : LeftInvariant d) (metric : IsSemimetric d) (x y : G) :
    d (x⁻¹*y) 1 = d x y := by
  simpa [metric.symmetric y x] using (left x (x⁻¹*y) 1).symm
abbrev RecoverByLeftDifference := @p259_l26 -- 259:22-26

theorem p259_l27 (left : LeftInvariant d) (metric : IsSemimetric d) :
    LengthLaws (fun x => d x 1) := by
  refine ⟨fun x => metric.nonnegative _ _,metric.diagonal 1,?_,?_⟩
  · intro x
    simpa using p259_l26 left metric x 1
  · intro x y
    simpa [show d (x*y) x = d y 1 by simpa using left x y 1,add_comm]
      using metric.triangle (x*y) x 1
abbrev LeftInvariantRadiusLaws := @p259_l27 -- 259:27-31

theorem p259_l32 [PseudoMetricSpace G] [IsTopologicalGroup G] (left : LeftInvariant (dist : G → G → ℝ)) :
    AbsoluteValueFunction (fun x : G => dist x 1) := by
  refine ⟨p259_l27 left distSemimetric,fun a u small => ?_⟩
  have limit : Tendsto u atTop (𝓝 1) := tendsto_iff_dist_tendsto_zero.mpr small
  apply tendsto_iff_dist_tendsto_zero.mp
  simpa using (limit.const_mul a).mul_const a⁻¹
abbrev LeftInvariantGroupRadius := @p259_l32 -- 259:32-35

theorem problem_12_1_1 (length : AbsoluteValueFunction p) :
    IsMetric (LeftDistance p) ↔ ∀ x, x ≠ 1 → 0 < p x := by
  refine ⟨fun metric x nonunit => ?_,fun positive =>
    ⟨example_12_1_1 length.toLengthLaws, fun x y different => positive _ ?_⟩⟩
  · simpa [LeftDistance,p258_l45] using metric.2 1 x (Ne.symm nonunit)
  exact fun unit => different (inv_mul_eq_one.mp unit)
abbrev PositiveLengthCharacterizesMetrics := @problem_12_1_1 -- 267:38-39

theorem problem_12_1_2 [PseudoMetricSpace G] :
    LeftInvariant (dist : G → G → ℝ) ↔ ∀ a : G, Function.Injective (a * ·) ∧ Isometry (a * ·) :=
  ⟨fun left a => ⟨mul_right_injective a,Isometry.of_dist_eq (left a)⟩,
    fun translations a x y => (translations a).2.dist_eq x y⟩
abbrev LeftTranslationsAreIsometries := @problem_12_1_2 -- 267:40 Isometry.of_dist_eq

theorem problem_12_1_7_a (length : LengthLaws p) :
    IsSemimetric (RightDistance p) ∧ RightInvariant (RightDistance p) := by
  constructor
  · refine ⟨fun _ _ => length.nonneg _,fun x y => ?_,fun x => ?_,fun x y z => ?_⟩
    · simpa [RightDistance,problem_12_1_7_distance] using (length.inverse (x*y⁻¹)).symm
    · simp [RightDistance,problem_12_1_7_distance,length.unit]
    simpa [RightDistance,problem_12_1_7_distance,mul_assoc] using length.triangle (x*y⁻¹) (y*z⁻¹)
  intro a x y
  simp [RightDistance,problem_12_1_7_distance,mul_assoc]
abbrev RightInvariantLengthSemimetric := @problem_12_1_7_a -- 267:60-62

theorem problem_12_1_7_b (length : AbsoluteValueFunction p) :
    letI := asSpace (problem_12_1_7_a length.toLengthLaws).1
    IsTopologicalGroup G := by
  let leftMetric := asSpace (example_12_1_1 length.toLengthLaws)
  let rightMetric := asSpace (problem_12_1_7_a length.toLengthLaws).1
  let leftTopology := leftMetric.toUniformSpace.toTopologicalSpace
  let rightTopology := rightMetric.toUniformSpace.toTopologicalSpace
  have same : leftTopology = rightTopology := by
    letI := leftMetric
    letI : TopologicalSpace G := leftTopology
    haveI : IsTopologicalGroup G := p259_l04 length
    have pull : rightTopology = TopologicalSpace.induced (Inv.inv : G → G) leftTopology := by
      apply TopologicalSpace.ext_nhds
      intro x
      rw [nhds_induced]
      have basis := @Metric.nhds_basis_ball G rightMetric x
      have balls (radius : ℝ) : @Metric.ball G rightMetric x radius =
          Inv.inv ⁻¹' Metric.ball x⁻¹ radius := by
        ext y
        change p (y*x⁻¹) < radius ↔ p ((y⁻¹)⁻¹*x⁻¹) < radius
        simp
      exact basis.ext ((Metric.nhds_basis_ball (x := x⁻¹)).comap Inv.inv)
        (fun r pos => ⟨r,pos,(balls r).ge⟩) (fun r pos => ⟨r,pos,(balls r).le⟩)
    exact (Homeomorph.inv G).isInducing.eq_induced.trans pull.symm
  change @IsTopologicalGroup G rightTopology _
  rw [← same]
  exact p259_l04 length
abbrev RightLengthTopologyGroupLaw := @problem_12_1_7_b -- 267:60-62

theorem problem_12_1_7_c [PseudoMetricSpace G] [IsTopologicalGroup G]
    (right : RightInvariant (dist : G → G → ℝ)) :
    AbsoluteValueFunction (fun x : G => dist x 1) := by
  refine ⟨⟨fun _ => dist_nonneg,dist_self _,fun x => ?_,fun x y => ?_⟩,fun a u small => ?_⟩
  · simpa [dist_comm (1 : G) x] using (right x x⁻¹ 1).symm
  · simpa [show dist (x*y) y = dist x 1 by simpa using right y x 1]
      using dist_triangle (x*y) y 1
  have limit : Tendsto u atTop (𝓝 1) := tendsto_iff_dist_tendsto_zero.mpr small
  apply tendsto_iff_dist_tendsto_zero.mp
  simpa using (limit.const_mul a).mul_const a⁻¹
abbrev RightInvariantGroupRadius := @problem_12_1_7_c -- 267:63-66

theorem problem_12_1_8_a (d : G → G → ℝ) :
    LeftInvariant (fun x y => d x⁻¹ y⁻¹) ↔ RightInvariant d := by
  constructor
  · intro left a x y
    simpa using left a⁻¹ x⁻¹ y⁻¹
  intro right a x y
  simpa using right a⁻¹ x⁻¹ y⁻¹
abbrev InversionExchangesTranslationSides := @problem_12_1_8_a -- 267:67-71

theorem problem_12_1_8_b (metric : IsSemimetric d) (right : RightInvariant d) (x : G) :
    d x⁻¹ (1 : G)⁻¹ = d x 1 := by
  simpa [metric.symmetric 1 x] using (right x x⁻¹ 1).symm
abbrev InversionPreservesRadius := @problem_12_1_8_b -- 267:71-268:10

theorem problem_12_1_9_a (length : LengthLaws p) (central : ∀ a x, p (a*x*a⁻¹) = p x) :
    AbsoluteValueFunction p ∧ BiInvariant (LeftDistance p) := by
  refine ⟨⟨length, fun a u limit => by simpa only [central] using limit⟩,
    example_12_1_2 p, fun a x y => ?_⟩
  simpa [LeftDistance,p258_l45,mul_assoc] using central a⁻¹ (x⁻¹*y)
abbrev CentralLengthGivesBiInvariance := @problem_12_1_9_a -- 268:11-16

theorem problem_12_1_9_b (metric : IsSemimetric d) (both : BiInvariant d) :
    LengthLaws (fun x => d x 1) ∧ ∀ a x, d (a*x*a⁻¹) 1 = d x 1 := by
  refine ⟨p259_l27 both.1 metric,fun a x => ?_⟩
  simpa using (both.2 a⁻¹ (a*x) (a*1)).trans (both.1 a x 1)
abbrev BiInvariantRadiusIsCentral := @problem_12_1_9_b -- 268:17-20

theorem problem_12_1_9_note (metric : IsSemimetric d) (both : BiInvariant d) :
    letI := asSpace metric
    IsTopologicalGroup G := by
  obtain ⟨laws,central⟩ := problem_12_1_9_b metric both
  have length := (problem_12_1_9_a laws central).1
  have same : LeftDistance (fun x => d x 1) = d := funext fun x => funext (p259_l26 both.1 metric x)
  have transfer : ∀ {other : G → G → ℝ} (valid : IsSemimetric other), d = other →
      @IsTopologicalGroup G (asSpace valid).toUniformSpace.toTopologicalSpace _ →
      @IsTopologicalGroup G (asSpace metric).toUniformSpace.toTopologicalSpace _ := by
    rintro _ valid rfl law
    exact law
  exact transfer (example_12_1_1 laws) same.symm (p259_l04 length)
abbrev BiInvariantSemimetricsAutomaticallyCompatible := @problem_12_1_9_note -- 268:18-20

end Wilansky.TopologyForAnalysis.Chapter12
