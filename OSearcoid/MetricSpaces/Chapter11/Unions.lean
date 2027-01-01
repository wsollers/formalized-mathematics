import OSearcoid.MetricSpaces.Chapter11.Criteria
import OSearcoid.MetricSpaces.Chapter08.Products
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Chapter01 Chapter04 Chapter08

def Chained {X : Type*} (family : Set (Set X)) :=
  ∀ A B : family, Relation.ReflTransGen
    (fun U V : family => (U.val ∩ V.val).Nonempty) A B

variable {X : Type*} [MetricSpace X] {family : Set (Set X)}

theorem theorem_11_4_1 (chain : Chained family)
    (connected : ∀ S ∈ family, IsPreconnected S) : IsPreconnected (⋃₀ family) := by
  rw [sUnion_eq_iUnion]
  exact IsPreconnected.iUnion_of_reflTransGen (fun S => connected S.val S.property) chain
abbrev UnionOfAnOverlapChainOfConnectedSetsIsConnected := @theorem_11_4_1

theorem p212_l08 (common : (⋂₀ family).Nonempty) : Chained family := by
  obtain ⟨point, member⟩ := common
  intro A B
  exact .single ⟨point, mem_sInter.mp member A A.property, mem_sInter.mp member B B.property⟩
abbrev ACommonPointSuppliesEveryOverlap := @p212_l08

theorem corollary_11_4_2 (_inhabited : family.Nonempty)
    (connected : ∀ S ∈ family, IsPreconnected S) (common : (⋂₀ family).Nonempty) :
    IsPreconnected (⋃₀ family) := theorem_11_4_1 (p212_l08 common) connected
abbrev CommonPointUnionsPreserveConnectedness := @corollary_11_4_2

abbrev circle := sphere (0 : ℂ) 1
def ellipse : Set ℂ := {z | 4 * z.re ^ 2 + z.im ^ 2 = 1}

theorem circleEquation (z : ℂ) : z ∈ circle ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [circle, mem_sphere, dist_zero_right]
  have identity := Complex.sq_norm_sub_sq_re z
  constructor
  · intro radius; rw [radius] at identity; linarith
  intro equation; nlinarith [norm_nonneg z]

theorem example_11_4_3_circle : IsPreconnected circle :=
  isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
abbrev ComplexUnitCircleIsConnected := example_11_4_3_circle

theorem example_11_4_3_ellipse : IsPreconnected ellipse := by
  let compress (z : ℂ) : ℂ := ⟨z.re / 2, z.im⟩
  have continuous : Continuous compress := by
    have formula : compress = fun z : ℂ => (↑(z.re / 2) : ℂ) + z.im * Complex.I := by
      funext z
      apply Complex.ext <;> simp [compress]
    rw [formula]; fun_prop
  have image : compress '' circle = ellipse := by
    ext z
    constructor
    · rintro ⟨w, member, rfl⟩
      change 4 * (w.re / 2) ^ 2 + w.im ^ 2 = 1
      linarith [(circleEquation w).mp member]
    intro member
    refine ⟨⟨2 * z.re, z.im⟩, (circleEquation _).mpr ?_, ?_⟩
    · change (2 * z.re) ^ 2 + z.im ^ 2 = 1
      change 4 * z.re ^ 2 + z.im ^ 2 = 1 at member
      linarith
    apply Complex.ext <;> simp [compress] <;> ring
  rw [← image]
  exact example_11_4_3_circle.image _ continuous.continuousOn
abbrev HorizontalCompressionGivesAConnectedEllipse := example_11_4_3_ellipse

theorem example_11_4_3_intersection : circle ∩ ellipse = {Complex.I, -Complex.I} := by
  ext z
  rw [mem_inter_iff, circleEquation, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨unit, oval⟩
    change 4 * z.re ^ 2 + z.im ^ 2 = 1 at oval
    have realZero : z.re = 0 := by nlinarith
    have signs : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp signs with pos | neg
    · left; apply Complex.ext <;> simp [realZero] <;> linarith
    · right; apply Complex.ext <;> simp [realZero] <;> linarith
  rintro (rfl | rfl) <;> norm_num [ellipse]
abbrev CircleAndEllipseMeetExactlyAtTheImaginaryPoles := example_11_4_3_intersection

theorem example_11_4_3 : (circle ∩ ellipse).Nonempty ∧ ¬ IsPreconnected (circle ∩ ellipse) := by
  rw [example_11_4_3_intersection,
    p210_l05 (S := ({Complex.I, -Complex.I} : Set ℂ)) (by simp)]
  refine ⟨⟨Complex.I, by simp⟩, fun small => ?_⟩
  have impossible := congrArg Complex.im (small
    (show Complex.I ∈ ({Complex.I, -Complex.I} : Set ℂ) by simp)
    (show -Complex.I ∈ ({Complex.I, -Complex.I} : Set ℂ) by simp))
  norm_num at impossible
abbrev TwoConnectedPlaneCurvesCanHaveDisconnectedIntersection := example_11_4_3

section Products
variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {space : MetricSpace (∀ i, E i)}

private theorem productTopology (product : definition_4_5_2_metric space) :
    underlyingTopology space = (inferInstance : TopologicalSpace (∀ i, E i)) :=
  TopologicalSpace.ext (by ext U; exact Set.ext_iff.mp (canonicalProduct product) U)

theorem p211_l19 (product : definition_4_5_2_metric space) {sets : ∀ i, Set (E i)}
    (connected : ∀ i, IsPreconnected (sets i)) :
    @IsPreconnected _ (underlyingTopology space) (univ.pi sets) := by
  rw [productTopology product]
  exact isPreconnected_univ_pi connected
abbrev FiniteProductsOfConnectedSubsetsAreConnected := @p211_l19

theorem theorem_11_4_4 [∀ i, Nonempty (E i)] (product : definition_4_5_2_metric space) :
    @PreconnectedSpace (∀ i, E i) (underlyingTopology space) ↔ ∀ i, PreconnectedSpace (E i) := by
  classical
  rw [productTopology product]
  constructor
  · intro connected i
    letI := connected
    let base := fun j => Classical.arbitrary (E j)
    have onto : Function.Surjective (fun x : ∀ j, E j => x i) := fun value =>
      ⟨Function.update base i value, Function.update_self i value base⟩
    exact preconnectedSpace_iff_univ.mpr
      (by rw [← onto.range_eq]; exact isPreconnected_range (continuous_apply i))
  intro factors
  letI : ∀ i, PreconnectedSpace (E i) := factors
  infer_instance
abbrev InhabitedFiniteProductIsConnectedExactlyWhenAllFactorsAre := @theorem_11_4_4

theorem p212_l36_counterexample :
    ∃ metric : MetricSpace (Fin 1 → unitInterval),
      definition_4_5_2_metric (X := fun _ => unitInterval) metric ∧
      (letI := metric
       letI := @PseudoMetricSpace.toPseudoEMetricSpace _ metric.toPseudoMetricSpace
       ¬∃ f : Slice (0 : Fin 1) (fun _ => (0 : unitInterval)) → unitInterval, Isometry f) := by
  let metric := scaleMetric (metricDist (Fin 1 → unitInterval)) (by norm_num : (0:ℝ) < 2)
  refine ⟨metric.toSpace, Eq.trans (scalePreservesTopology (X := Fin 1 → unitInterval)
    (by norm_num : (0:ℝ) < 2)) (Set.ext fun W => (boxTopology W).symm), ?_⟩
  let left : Slice (0 : Fin 1) (fun _ => (0 : unitInterval)) := ⟨fun _ => 0, fun _ _ => rfl⟩
  let right : Slice (0 : Fin 1) (fun _ => (0 : unitInterval)) :=
    ⟨fun _ => 1, fun i different => (different (Subsingleton.elim i 0)).elim⟩
  rintro ⟨f, preserves⟩
  have equal : dist (f left) (f right) = 2 * dist left.val right.val := by
    letI := metric.toSpace.toPseudoMetricSpace
    exact preserves.dist_eq left right
  rw [p034_l07 (example_1_6_3 (fun _ : Fin 1 => unitInterval)).2.2] at equal
  change dist (f left).val (f right).val = 2 * dist (0:ℝ) 1 at equal
  norm_num [Real.dist_eq] at equal
  have bound : |(f left).val - (f right).val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(f left).property.1, (f left).property.2,
      (f right).property.1, (f right).property.2]
  linarith
abbrev AProductMetricMayDistortAnAxis := p212_l36_counterexample

-- Homeomorphic, not isometric, because of Errata OSearcoid-031.
theorem p212_l36_homeomorphic [∀ i, Nonempty (E i)]
    (product : definition_4_5_2_metric space) (i : ι) (base : ∀ j, E j)
    (connected : PreconnectedSpace (E i)) :
    letI := space
    PreconnectedSpace (Chapter01.Slice i base) := by
  letI := space
  letI := connected
  exact (example_8_8_5 product i base).symm.surjective.denseRange.preconnectedSpace
    (example_8_8_5 product i base).symm.continuous
abbrev AHomeomorphicAxisSufficesForConnectedness := @p212_l36_homeomorphic

def axes (E : ι → Type*) : Set (Set (∀ i, E i)) :=
  {U | ∃ (j : ι) (a : ∀ i, E i), U = {x | ∀ i, i ≠ j → x i = a i}}

theorem p212_l37 (E : ι → Type*) : Chained (axes E) ∧ ⋃₀ axes E = univ := by
  classical
  let axis (j : ι) (a : ∀ i, E i) : axes E :=
    ⟨{x | ∀ i, i ≠ j → x i = a i}, j, a, rfl⟩
  have through (j : ι) (a : ∀ i, E i) : a ∈ (axis j a).val := fun _ _ => rfl
  constructor
  · rintro ⟨_, i, a, rfl⟩ ⟨_, j, b, rfl⟩
    let mix (J : Finset ι) (k : ι) := if k ∈ J then b k else a k
    have route (J : Finset ι) : Relation.ReflTransGen
        (fun U V : axes E => (U.val ∩ V.val).Nonempty) (axis i a) (axis j (mix J)) := by
      induction J using Finset.induction_on with
      | empty =>
        rw [show mix ∅ = a by funext k; simp [mix]]
        exact .single ⟨a, through i a, through j a⟩
      | @insert k J _ previous =>
        have move : mix (insert k J) ∈ (axis k (mix J)).val := by
          intro l different
          simp [mix, different]
        exact .tail (b := axis k (mix J)) (.tail previous ⟨mix J, through j _, through k _⟩)
          ⟨mix (insert k J), move, through j _⟩
    have complete := route Finset.univ
    rw [show mix Finset.univ = b by funext k; simp [mix]] at complete
    exact complete
  exact eq_univ_of_forall fun a =>
    mem_sUnion.mpr ⟨_, (axis (Classical.arbitrary ι) a).property, through _ a⟩
abbrev CoordinateSlicesCoverTheProductAndFormAnOverlapChain := @p212_l37

end Products
end OSearcoid.MetricSpaces.Chapter11
