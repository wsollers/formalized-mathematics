import Wilansky.TopologyForAnalysis.Chapter14.PlankEdges
import Wilansky.TopologyForAnalysis.Chapter06.Separation
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane
import Wilansky.TopologyForAnalysis.Chapter08.IntervalTests
import Wilansky.TopologyForAnalysis.Chapter10.Applications
import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Wilansky.TopologyForAnalysis.Chapter11.Initial
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter12.GroupUniformities
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace Chapter04 Chapter08
local instance : LocallyCompactSpace CountableOrdinals := p339_l50.1
local instance : LocallyCompactSpace Plank := p342_l34.2.2
variable {X : Type*} [TopologicalSpace X] {A B : Set X}

abbrev p343_l29_a := @Chapter04.problem_4_3_2_a
abbrev SubspacesRetainCompleteRegularity := @p343_l29_a -- 343:28-30 | Complete regularity passes to subspaces.
abbrev p343_l29_b := @Chapter06.theorem_6_7_3_cr
abbrev CompleteRegularityProductive := @p343_l29_b -- 343:28-30 | Products retain complete regularity.
abbrev p343_l30 := @Chapter08.theorem_8_2_2
abbrev TychonoffCubeRepresentation := @p343_l30 -- 343:29-30 | Cube embeddings characterize Tychonoff spaces.
abbrev p343_l31 := @Chapter11.theorem_11_4_5
abbrev CompletelyRegularUniformization := @p343_l31 -- 343:31 | Complete regularity suffices for a compatible uniformity.
abbrev p343_l32 := @Chapter08.p166_l56
abbrev TychonoffBetaCompactification := @p343_l32 -- 343:31-32 | Compact Hausdorff realization of beta for Tychonoff spaces.
abbrev p343_l33 := @Chapter11.theorem_11_5_2
abbrev UniformImpliesCompletelyRegular := @p343_l33 -- 343:32-35 | Uniform spaces are completely regular.
abbrev p343_l34_group := @Chapter12.theorem_12_1_4_regular
abbrev CompleteRegularityForGroups := @p343_l34_group -- 343:33-34 | Topological groups carry completely regular topologies.
abbrev p343_l34_vector := @Chapter12.problem_12_4_1_a
abbrev CompleteRegularityForVectorSpaces := @p343_l34_vector -- 343:33-34 | Topological vector spaces are completely regular.
abbrev p343_l36 := Chapter06.example_6_7_3_c
abbrev NormalityNotProductive := p343_l36 -- 343:35-37 | The lower-limit plane fails normality despite its normal factors.
abbrev p343_l37 := p343_l03
abbrev NormalityNotHereditary := p343_l37 -- 343:36-38 | Deleting a single point can destroy normality.
abbrev p343_l40 := Chapter12.problem_12_1_122
abbrev NonnormalTopologicalAdditiveGroup := p343_l40 -- 343:40-42 | The product real vector group is not normal.
theorem p343_l41 : IsTopologicalAddGroup (ℝ → ℝ) ∧ ContinuousSMul ℝ (ℝ → ℝ) ∧
    ¬ NormalSpace (ℝ → ℝ) :=
  ⟨inferInstance,inferInstance,Chapter12.problem_12_1_122.2.2.2.1⟩
abbrev NonnormalRealVectorSpace := p343_l41 -- 343:40-42 | Coordinate operations make the nonnormal product a real topological vector space.
theorem p344_l03 [T4Space X] : T35Space X := inferInstance
abbrev NormalHausdorffImpliesTychonoff := @p344_l03 -- 344:3-9 | Include the normal Hausdorff class in the Tychonoff class.

abbrev example_14_7_1_a := @Chapter08.theorem_8_3_2_b
abbrev NormalRemainderExcludesSequenceLimits := @example_14_7_1_a -- 344:10-12 | In normal Hausdorff spaces sequences cannot reach beta remainder points.
theorem example_14_7_1_b : T35Space Plank ∧ ∃ z : Beta Plank,
    z ∉ range eta ∧ Tendsto (eta ∘ rim) atTop (𝓝 z) := by
  obtain ⟨h,agrees⟩ := p342_l58
  refine ⟨inferInstance,h.symm MissingCorner,?_,?_⟩
  · rintro ⟨p,hit⟩
    exact p.property ((congrFun agrees p).symm.trans (h.eq_symm_apply.mp hit))
  refine ((h.symm.continuous.tendsto MissingCorner).comp problem_14_6_1.2).congr fun n => ?_
  exact h.symm_apply_eq.mpr (congrFun agrees (rim n)).symm
abbrev PlankSequenceReachesBetaRemainder := example_14_7_1_b -- 344:11-13 | The deleted corner becomes a sequential limit in beta.
abbrev example_14_7_1_c := @Chapter10.problem_10_2_112
abbrev TychonoffRemainderCharacterObstruction := @example_14_7_1_c -- 344:12-14 | Remainder points still lack countable neighborhood bases.
abbrev example_14_7_2_a := @Chapter08.theorem_8_5_3
abbrev NormalClosedRealExtension := @example_14_7_2_a -- 344:15-17 | Every closed subset of a normal space admits real extension.
theorem example_14_7_2_b : T35Space Plank ∧ IsClosed shortEdge ∧
    ¬ CEmbedded (Subtype.val : shortEdge → Plank) :=
  ⟨inferInstance,problem_14_6_2.1,fun extend => problem_14_6_3 (example_8_5_2_a extend)⟩
abbrev TychonoffClosedExtensionFailure := example_14_7_2_b -- 344:16-17 | Even bounded extension fails on the short edge.
abbrev example_14_7_2_c := @Chapter08.corollary_8_5_1
abbrev CompactRealExtension := @example_14_7_2_c -- 344:18-19 | Real functions on compact subsets of Tychonoff spaces extend.
abbrev example_14_7_2_d := @Chapter10.theorem_10_2_4
abbrev LocallyFiniteSequenceExtension := @example_14_7_2_d -- 344:19-20 | Tests extend from points chosen in disjoint locally finite open sets.
abbrev example_14_7_2_e := @Chapter04.p081_l08
abbrev NormalClosedSeparation := @example_14_7_2_e -- 344:20-22 | Normality completely separates closed pairs.
abbrev example_14_7_2_f := @Chapter08.problem_8_3_5
abbrev TychonoffCompactClosedSeparation := @example_14_7_2_f -- 344:22-24 | Compactness of one closed set suffices in the Tychonoff case.
abbrev example_14_7_3 := @Chapter10.theorem_10_2_5_b
abbrev LocallyFiniteOpenObstructionToPseudocompactness := @example_14_7_3 -- 344:25-32 | Locally finite disjoint open families must be finite under complete regularity and pseudocompactness.
-- `[T4Space X]` in place of normality alone because of Errata Wilansky-043.
theorem example_14_7_3_normal_corrected [T4Space X] :
    Pseudocompact X ↔ Chapter10.finiteFamilyTest (@IsOpen X _) := Chapter10.theorem_10_2_5_b
abbrev NormalLocallyFiniteOpenObstruction := @example_14_7_3_normal_corrected -- 344:25-31 | In particular the obstruction holds in normal Hausdorff spaces.

theorem p344_l49 (zeroA : IsContinuousZeroSet A) (zeroB : IsContinuousZeroSet B)
    (apart : Disjoint A B) : CompletelySeparated A B := by
  obtain ⟨f,rfl⟩ := zeroA
  obtain ⟨g,rfl⟩ := zeroB
  have positive (x : X) : 0 < |f x| + |g x| := by
    by_cases zero : f x = 0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _)
        (abs_pos.mpr (fun other => disjoint_left.mp apart zero other))
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr zero) (abs_nonneg _)
  refine ⟨⟨fun x => |f x| / (|f x| + |g x|),
    f.continuous.abs.div (f.continuous.abs.add g.continuous.abs) (fun x => (positive x).ne')⟩,
    ?_,?_,fun x => ⟨div_nonneg (abs_nonneg _) (positive x).le,
      (div_le_one (positive x)).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩⟩
  · intro x hit
    change |f x| / _ = 0
    rw [show f x = 0 from hit,abs_zero,zero_div]
  intro x hit
  change |f x| / _ = 1
  exact (div_eq_iff (positive x).ne').mpr (by rw [one_mul,show g x = 0 from hit,abs_zero,add_zero])
abbrev DisjointZeroSetsCompletelySeparated := @p344_l49 -- 344:46-54 | Normalize the two absolute values by their positive sum.

theorem p344_l39 [T35Space X] :
    Disjoint (closure (eta '' A)) (closure (eta '' B)) ↔ CompletelySeparated A B := by
  constructor
  · intro apart
    obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11 isClosed_closure isClosed_closure apart
    exact ⟨⟨f ∘ eta,f.continuous.comp etaContinuous⟩,
      fun _ hit => zero (subset_closure (mem_image_of_mem _ hit)),
      fun _ hit => one (subset_closure (mem_image_of_mem _ hit)),fun _ => bounds _⟩
  rintro ⟨f,zero,one,bounds⟩
  obtain ⟨F,agrees⟩ := problem_8_3_1 f
    ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact (bounds x).2⟩,⟨0,by rintro _ ⟨x,rfl⟩; exact (bounds x).1⟩⟩
  have left : closure (eta '' A) ⊆ F ⁻¹' {0} := by
    apply closure_minimal _ (isClosed_singleton.preimage F.continuous)
    rintro _ ⟨x,hit,rfl⟩; exact (congrFun agrees x).trans (zero hit)
  have right : closure (eta '' B) ⊆ F ⁻¹' {1} := by
    apply closure_minimal _ (isClosed_singleton.preimage F.continuous)
    rintro _ ⟨x,hit,rfl⟩; exact (congrFun agrees x).trans (one hit)
  exact disjoint_left.mpr fun p first second => zero_ne_one
    ((show F p = 0 from left first).symm.trans (right second))
abbrev BetaDisjointClosureCriterion := @p344_l39 -- 344:35-41 | Restriction and extension of separators give the exact beta-closure test.
theorem example_14_7_4_a [T4Space X] (closedA : IsClosed A) (closedB : IsClosed B)
    (apart : Disjoint A B) : Disjoint (closure (eta '' A)) (closure (eta '' B)) :=
  p344_l39.mpr (p081_l08 closedA closedB apart)
abbrev NormalClosedPairsStayApartInBeta := @example_14_7_4_a -- 344:33-37 | Normal Hausdorff closed pairs keep disjoint closures.
theorem example_14_7_4_b : IsClosed longEdge ∧ IsClosed shortEdge ∧ Disjoint longEdge shortEdge ∧
    ¬ Disjoint (closure (eta '' longEdge)) (closure (eta '' shortEdge)) :=
  ⟨problem_14_6_201.1,problem_14_6_201.2.1,problem_14_6_201.2.2.1,
    fun apart => problem_14_6_201.2.2.2 (separatedOutside (p344_l39.mp apart))⟩
abbrev PlankEdgeClosuresMeetInBeta := example_14_7_4_b -- 344:37-40 | Inseparable closed edges cannot retain disjoint beta closures.
theorem example_14_7_4_c [T35Space X] (zeroA : IsContinuousZeroSet A)
    (zeroB : IsContinuousZeroSet B) (apart : Disjoint A B) :
    Disjoint (closure (eta '' A)) (closure (eta '' B)) :=
  p344_l39.mpr (p344_l49 zeroA zeroB apart)
abbrev TychonoffZeroPairsStayApartInBeta := @example_14_7_4_c -- 344:41-45 | For disjoint zero sets no normality hypothesis is required.

theorem p345_l03 [CompletelyRegularSpace X] (closed : IsClosed A) :
    A = ⋂₀ {Z | IsContinuousZeroSet Z ∧ A ⊆ Z} := by
  apply Subset.antisymm (subset_sInter fun _ hit => hit.2)
  intro x member
  by_contra outside
  obtain ⟨f,zero,one,_⟩ := p081_l10.mp inferInstance x A closed outside
  let g : C(X,ℝ) := ⟨fun y => 1 - f y,continuous_const.sub f.continuous⟩
  have hit : g x = 0 := mem_sInter.mp member {y | g y = 0}
    ⟨⟨g,rfl⟩,fun y hy => sub_eq_zero.mpr (one hy).symm⟩
  exact one_ne_zero ((sub_eq_zero.mp hit).trans (zero rfl))
abbrev ClosedSetsIntersectZeroSupersets := @p345_l03 -- 344:54-345:5 | Each exterior point is excluded by a continuous zero superset.
abbrev p345_l05 := @Chapter08.definition_8_6_1_z
abbrev RealcompactificationZeroFamilies := @p345_l05 -- 345:5-7 | Vanishing at a realcompactification point supplies a family of zero sets.
abbrev p345_l07 := @Chapter08.problem_8_6_117
abbrev ZeroFamilyFiniteCoverTest := @p345_l07 -- 345:6-7 | A finite zero cover of a member contains a test vanishing at the same point.

end Wilansky.TopologyForAnalysis.Chapter14
