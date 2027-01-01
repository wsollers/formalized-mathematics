import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter04.ClopenCover
import Wilansky.TopologyForAnalysis.Chapter03.Density

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
open scoped unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {A B : Set X}

def p081_l05 (f : C(X, ℝ)) (A B : Set X) :=
  EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1
abbrev Separates := @p081_l05
def p081_l06 (A B : Set X) := ∃ f : C(X, ℝ), Separates f A B
abbrev CompletelySeparated := @p081_l06
theorem p081_l08 [NormalSpace X] (left : IsClosed A) (right : IsClosed B)
    (apart : Disjoint A B) : CompletelySeparated A B := theorem_4_2_11 left right apart
abbrev NormalClosedPairsCompletelySeparated := @p081_l08
theorem p081_l10 : CompletelyRegularSpace X ↔ ∀ x : X, ∀ F : Set X, IsClosed F →
    x ∉ F → CompletelySeparated {x} F := by
  constructor
  · intro regular x F closed outside
    obtain ⟨f,continuous,zero,one⟩ := CompletelyRegularSpace.completely_regular x F closed outside
    refine ⟨⟨fun y => (f y : ℝ),continuous_subtype_val.comp continuous⟩,
      ?_,fun y inside => congrArg Subtype.val (one inside),fun y => (f y).property⟩
    rintro _ rfl; exact congrArg Subtype.val zero
  · intro separates
    constructor
    intro x F closed outside
    obtain ⟨f,zero,one,bounds⟩ := separates x F closed outside
    exact ⟨fun y => ⟨f y,bounds y⟩,f.continuous.subtype_mk _,Subtype.ext (zero rfl),
      fun _ inside => Subtype.ext (one inside)⟩
abbrev CompleteRegularityCriterion := @p081_l10
theorem p081_l13 : T35Space X ↔ CompletelyRegularSpace X ∧ T1Space X :=
  ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => by constructor <;> infer_instance⟩
abbrev TychonoffConvention := @p081_l13
theorem theorem_4_3_1 : (T4Space X → T35Space X) ∧ (T35Space X → T3Space X) ∧
    (T3Space X → T2Space X) ∧ (T2Space X → T1Space X) ∧ (T1Space X → T0Space X) := p066_l07
abbrev SixLevelHierarchy := @theorem_4_3_1

theorem p081_l31_t0 : @T0Space ℝ rayTopology ∧ ¬ @T1Space ℝ rayTopology :=
  ⟨example_4_1_2,p067_l07⟩
abbrev KolmogorovNotClosedPoints := p081_l31_t0
theorem p081_l31_t1 : @T1Space ℕ .cofinite ∧ ¬ @T2Space ℕ .cofinite :=
  ⟨p067_l08 ℕ,p067_l26 ℕ⟩
abbrev ClosedPointsNotHausdorff := p081_l31_t1
theorem p069_l13 : @T2Space ℝ rationalRefinement ∧ ¬ @T3Space ℝ rationalRefinement :=
  ⟨problem_4_1_202_a.1,problem_4_1_205_a.2.2⟩
abbrev HausdorffNotRegular := p069_l13
theorem p069_l14 : @T3Space Grid gridTopology ∧ ¬ @T4Space Grid gridTopology := by
  letI : TopologicalSpace Grid := gridTopology
  haveI : T35Space Grid := p081_l31_t35.1
  exact ⟨inferInstance,p081_l31_t35.2⟩
abbrev RegularHausdorffNotNormal := p069_l14

theorem p081_l34 [CompletelyRegularSpace X] : RegularSpace X := inferInstance
abbrev CompleteRegularityImpliesRegularity := @p081_l34

theorem separatedOutside (separated : CompletelySeparated A B) : SeparatedNhds A B := by
  obtain ⟨f,zero,one,_⟩ := separated
  refine ⟨{x | f x < 1/2},{x | 1/2 < f x},problem_4_2_5_a f.continuous _,
    problem_4_2_5_b f.continuous _,?_,?_,disjoint_left.2 fun x below above =>
      lt_asymm (show f x < 1/2 from below) (show 1/2 < f x from above)⟩
  · intro x member; change f x < 1/2; rw [zero member]; norm_num
  · intro x member; change 1/2 < f x; rw [one member]; norm_num

theorem theorem_4_3_2_interval [CompletelyRegularSpace X] (F : Filter X) (x : X) :
    F ≤ 𝓝 x ↔ ∀ f : C(X,I), Tendsto f F (𝓝 (f x)) := by
  refine ⟨fun limit f => f.continuous.continuousAt.mono_left limit,fun test => ?_⟩
  intro U near
  obtain ⟨V,inside,opened,member⟩ := mem_nhds_iff.1 near
  obtain ⟨f,continuous,zero,one⟩ := CompletelyRegularSpace.completely_regular_isOpen x V opened member
  have nearZero : ({1}ᶜ : Set I) ∈ 𝓝 (f x) := isClosed_singleton.isOpen_compl.mem_nhds (by simp [zero])
  refine mem_of_superset ((test ⟨f,continuous⟩) nearZero) fun y small => inside ?_
  by_contra outside
  exact small (one outside)
abbrev FilterDetectedByIntervalMaps := @theorem_4_3_2_interval
theorem theorem_4_3_2 [CompletelyRegularSpace X] (F : Filter X) [F.NeBot] (x : X) :
    F ≤ 𝓝 x ↔ ∀ f : C(X,ℝ), Tendsto f F (𝓝 (f x)) := by
  refine ⟨fun limit f => f.continuous.continuousAt.mono_left limit,fun test =>
    (theorem_4_3_2_interval F x).2 fun f => ?_⟩
  exact IsEmbedding.subtypeVal.tendsto_nhds_iff.2
    (test ⟨fun y => (f y : ℝ),continuous_subtype_val.comp f.continuous⟩)
abbrev FilterDetectedByRealMaps := @theorem_4_3_2

section
variable [CompletelyRegularSpace X] {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]
theorem theorem_4_3_2_net (net : D → X) (x : X) : Tendsto net atTop (𝓝 x) ↔
    ∀ f : C(X,ℝ), Tendsto (f ∘ net) atTop (𝓝 (f x)) := by
  simpa only [Tendsto,map_map] using theorem_4_3_2 (map net atTop) x
abbrev NetDetectedByRealMaps := @theorem_4_3_2_net
theorem theorem_4_3_2_interval_net (net : D → X) (x : X) : Tendsto net atTop (𝓝 x) ↔
    ∀ f : C(X,I), Tendsto (f ∘ net) atTop (𝓝 (f x)) := by
  simpa only [Tendsto,map_map] using theorem_4_3_2_interval (map net atTop) x
abbrev NetDetectedByIntervalMaps := @theorem_4_3_2_interval_net
end

theorem theorem_4_3_3_a (M : Type*) [PseudoMetricSpace M] : NormalSpace M := p069_l07 M
abbrev PseudometricNormal := theorem_4_3_3_a
theorem theorem_4_3_3_b (M : Type*) [PseudoMetricSpace M] : CompletelyRegularSpace M := inferInstance
abbrev PseudometricCompletelyRegular := theorem_4_3_3_b
theorem theorem_4_3_3_c (M : Type*) [MetricSpace M] : T4Space M := p069_l08 M
abbrev MetricNormalWithClosedPoints := theorem_4_3_3_c
theorem p082_l39 {M : Type*} [PseudoMetricSpace M] [T0Space M] : T4Space M := by
  haveI : T1Space M := problem_4_1_10
  exact p069_l04.2 ⟨inferInstance,inferInstance⟩
abbrev KolmogorovPseudometricTFour := @p082_l39
theorem p082_l20_counterexample :
    IsClosed (∅ : Set ℝ) ∧ IsClosed ({0} : Set ℝ) ∧ Disjoint (∅ : Set ℝ) {0} ∧
      Metric.infDist (0 : ℝ) ∅ + Metric.infDist (0 : ℝ) {0} = 0 := by
  exact ⟨isClosed_empty,isClosed_singleton,by simp,by
    rw [Metric.infDist_empty,Metric.infDist_zero_of_mem (mem_singleton _),zero_add]⟩
abbrev EmptySideMakesDistanceDenominatorVanish := p082_l20_counterexample

-- `A.Nonempty` and `B.Nonempty` added because of Errata Wilansky-020.
theorem p082_l20_corrected {M : Type*} [PseudoMetricSpace M] {A B : Set M}
    (left : IsClosed A) (right : IsClosed B) (first : A.Nonempty) (second : B.Nonempty)
    (apart : Disjoint A B) :
    ∃ f : C(M, ℝ), Separates f A B ∧ ∀ x,
      f x = Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B) := by
  have positive (x : M) : 0 < Metric.infDist x A + Metric.infDist x B := by
    by_cases member : x ∈ A
    · exact add_pos_of_nonneg_of_pos Metric.infDist_nonneg
        (lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm (mt (right.mem_iff_infDist_zero second).2
          (disjoint_left.1 apart member))))
    · exact add_pos_of_pos_of_nonneg
        (lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm (mt (left.mem_iff_infDist_zero first).2 member)))
        Metric.infDist_nonneg
  have continuous := (problem_4_2_12_b A).div ((problem_4_2_12_b A).add (problem_4_2_12_b B))
    fun x => (positive x).ne'
  refine ⟨⟨_,continuous⟩,⟨?_,?_,fun x => ⟨div_nonneg Metric.infDist_nonneg (positive x).le,
    (div_le_one (positive x)).2 (le_add_of_nonneg_right Metric.infDist_nonneg)⟩⟩,fun _ => rfl⟩
  · intro x member
    change Metric.infDist x A / _ = 0
    rw [Metric.infDist_zero_of_mem member,zero_div]
  · intro x member
    change Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B) = 1
    rw [div_eq_iff (positive x).ne',Metric.infDist_zero_of_mem member,add_zero,one_mul]
abbrev DistanceRatioSeparator := @p082_l20_corrected

theorem p082_l33 {M : Type*} [PseudoMetricSpace M] (a : M) {B : Set M}
    (closed : IsClosed B) (outside : a ∉ B) (inhabited : B.Nonempty) :
    ∃ f : C(M,ℝ), Separates f {a} B ∧
      ∀ x, f x = Metric.infDist x {a} / (Metric.infDist x {a} + Metric.infDist x B) := by
  have apart : Disjoint (closure {a}) B := by
    apply disjoint_left.2
    intro x adherent member
    have follows : a ⤳ x := specializes_iff_mem_closure.2 adherent
    exact outside (closure_minimal (singleton_subset_iff.2 member) closed
      (specializes_iff_mem_closure.1 follows.symm))
  obtain ⟨f,⟨zero,one,bounds⟩,formula⟩ := p082_l20_corrected isClosed_closure closed
    (singleton_nonempty a).closure inhabited apart
  exact ⟨f,⟨fun _ inside => zero (subset_closure inside),one,bounds⟩,
    fun x => by simpa only [Metric.infDist_closure] using formula x⟩
abbrev DistanceRatioForPointAndClosedSet := @p082_l33

theorem problem_4_3_1 : CompletelyRegularSpace X ↔ ∀ x : X, ∀ U ∈ 𝓝 x,
    ∃ f : C(X,ℝ), Separates f Uᶜ {x} := by
  have reverse {A B : Set X} (apart : CompletelySeparated A B) : CompletelySeparated B A := by
    obtain ⟨f,zero,one,bounds⟩ := apart
    refine ⟨⟨fun y => 1 - f y,continuous_const.sub f.continuous⟩,?_,?_,fun y => ?_⟩
    · intro y member; change 1 - f y = 0; rw [one member]; simp
    · intro y member; change 1 - f y = 1; rw [zero member]; simp
    · exact ⟨sub_nonneg.2 (bounds y).2,sub_le_self _ (bounds y).1⟩
  rw [p081_l10]
  constructor
  · intro separates x U near
    obtain ⟨V,inside,opened,member⟩ := mem_nhds_iff.1 near
    obtain ⟨f,zero,one,bounds⟩ := reverse (separates x Vᶜ opened.isClosed_compl (not_not.2 member))
    exact ⟨f,zero.mono (compl_subset_compl.2 inside),one,bounds⟩
  · intro separates x F closed outside
    have apart : CompletelySeparated (Fᶜ)ᶜ {x} := separates x _ (closed.isOpen_compl.mem_nhds outside)
    rw [compl_compl] at apart
    exact reverse apart
abbrev BumpsCharacterizeCompleteRegularity := @problem_4_3_1
theorem problem_4_3_2_a : Hereditary (@CompletelyRegularSpace.{u}) := by
  intro X topology regular S; infer_instance
abbrev CompleteRegularityHereditary := problem_4_3_2_a
theorem problem_4_3_2_b : Hereditary (@T35Space.{u}) := by
  intro X topology separated S; infer_instance
abbrev TychonoffHereditary := problem_4_3_2_b
theorem problem_4_3_2_hint {S : Set X} {F : Set S} (closed : IsClosed F)
    {x : S} (outside : x ∉ F) :
    ∃ K : Set X, IsClosed K ∧ x.val ∉ K ∧ Subtype.val ⁻¹' K = F ∧
    ∀ f : C(X,ℝ), Separates f {x.val} K →
      Separates ⟨S.restrict f,f.continuous.comp continuous_subtype_val⟩ {x} F := by
  obtain ⟨K,ambient,rfl⟩ := isClosed_induced_iff.1 closed
  refine ⟨K,ambient,outside,rfl,?_⟩
  rintro f ⟨zero,one,bounds⟩
  refine ⟨?_,fun y inside => one inside,fun y => bounds y⟩
  rintro _ rfl
  exact zero rfl
abbrev RestrictAmbientSeparator := @problem_4_3_2_hint
theorem problem_4_3_3_a : @NormalSpace Bool (ExcludedPointTopology true) ∧
    ¬ @CompletelyRegularSpace Bool (ExcludedPointTopology true) := by
  letI := ExcludedPointTopology true
  exact ⟨problem_4_1_8_b true,fun _ => problem_4_1_8_c_corrected true p081_l34⟩
abbrev NormalWithoutCompleteRegularity := problem_4_3_3_a
theorem problem_4_3_3_b [NormalSpace X] [T1Space X] : CompletelyRegularSpace X := inferInstance
abbrev NormalClosedPointsCompletelyRegular := @problem_4_3_3_b
theorem problem_4_3_3_c [NormalSpace X] [RegularSpace X] : CompletelyRegularSpace X := inferInstance
abbrev NormalRegularCompletelyRegular := @problem_4_3_3_c
theorem problem_4_3_101 (apart : CompletelySeparated A B) :
    CompletelySeparated (closure A) (closure B) := by
  obtain ⟨f,zero,one,bounds⟩ := apart
  exact ⟨f,zero.closure f.continuous continuous_const,one.closure f.continuous continuous_const,bounds⟩
abbrev CompleteSeparationOfClosures := @problem_4_3_101
theorem problem_4_3_102 {u v : ℝ} (gap : u < v) (f : C(X,ℝ))
    (left : ∀ x ∈ A, f x ≤ u) (right : ∀ x ∈ B, v ≤ f x) : CompletelySeparated A B := by
  let g := fun x => min 1 (max 0 ((f x - u)/(v-u)))
  have continuous : Continuous g := continuous_const.min
    (continuous_const.max ((f.continuous.sub continuous_const).div_const _))
  refine ⟨⟨g,continuous⟩,?_,?_,fun x => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩⟩
  · intro x member
    change g x = 0
    simp [g,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (left x member))
      (sub_nonneg.2 gap.le))]
  · intro x member
    have shifted : v-u ≤ f x-u := by linarith [right x member]
    exact min_eq_left (le_trans ((one_le_div (sub_pos.2 gap)).2 shifted)
      (le_max_right ..))
abbrev ClippedAffineSeparator := @problem_4_3_102
theorem problem_4_3_103 (clopens : ZeroDimensional X) : CompletelyRegularSpace X := by
  obtain ⟨basis,base,both⟩ := clopens
  apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ member => (show IsClopen _ from member).2)
  intro x U member opened
  obtain ⟨V,belongs,inside,smaller⟩ := base.exists_subset_of_mem_open member opened
  exact ⟨V,both V belongs,inside,smaller⟩
abbrev ClopenBasisCompletelyRegular := @problem_4_3_103
theorem problem_4_3_106 : @NormalSpace ℕ DensityTopology := by
  letI : TopologicalSpace ℕ := DensityTopology
  apply problem_4_1_119
  refine ⟨0,fun isolated => ?_,fun n nonisolated => ?_⟩
  · obtain ⟨y,inside,outside⟩ := accPt_iff_nhds.1 ((problem_3_1_108_b 0).2 rfl)
      _ (isolated.mem_nhds rfl)
    exact outside inside.1
  · by_contra nonzero
    exact nonisolated (fun member => (nonzero (Eq.symm member)).elim)
abbrev DensityTopologyNormal := problem_4_3_106
theorem problem_4_3_108 [Countable X] [CompletelyRegularSpace X] : ZeroDimensional X :=
  ⟨{U | IsClopen (U : Set X)},CompletelyRegularSpace.isTopologicalBasis_clopens_of_cardinalMk_lt_continuum
    (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum),fun _ member => member⟩
abbrev CountableCompletelyRegularClopenBasis := @problem_4_3_108

end Wilansky.TopologyForAnalysis.Chapter04
