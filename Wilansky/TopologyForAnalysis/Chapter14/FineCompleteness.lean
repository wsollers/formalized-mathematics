import Wilansky.TopologyForAnalysis.Chapter14.EvenCovers
import Wilansky.TopologyForAnalysis.Chapter11.Alternatives
import Wilansky.TopologyForAnalysis.Chapter11.Refinements
import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter08.RealTargets
import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests
import Wilansky.TopologyForAnalysis.Chapter08.Retracts

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology UniformSpace Chapter04 Chapter08 Chapter10 Chapter11
open scoped Uniformity
variable {X : Type*}

def p337_l54 (X : Type*) [t : TopologicalSpace X] :=
  ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @CompleteSpace X u
abbrev UniformlyCompletable := p337_l54 -- 337:53-55 | Existence of some complete compatible uniform structure.
theorem p337_l55 [u : UniformSpace X] [CompleteSpace X] : UniformlyCompletable X :=
  ⟨u,rfl,inferInstance⟩
abbrev CompleteImpliesUniformlyCompletable := @p337_l55 -- 337:55 | A complete structure is itself a witness.
theorem p337_l55_realcompact [TopologicalSpace X] [T35Space X] (real : Realcompact X) :
    UniformlyCompletable X :=
  ⟨RealUniformity X,example_11_4_4_b,example_11_4_5.mpr real⟩
abbrev RealcompactImpliesUniformlyCompletable := @p337_l55_realcompact -- 337:55-56 | The real-test structure suffices on a realcompact space.
theorem p337_l56 [d : MetricSpace X] : UniformlyCompletable X :=
  ⟨d.toUniformSpace ⊓ RealUniformity X,example_11_4_1⟩
abbrev MetricImpliesUniformlyCompletable := @p337_l56 -- 337:56 | Refine the metric structure using all continuous real tests.
theorem p338_l03 [u : UniformSpace X] (fine : 𝓤 X = DiagonalFilter X) :
    UniformlyCompletable X ↔ CompleteSpace X := by
  refine ⟨?_,fun complete => p337_l55⟩
  rintro ⟨v,same,complete⟩
  refine corollary_11_3_1_a ?_ same
  change 𝓤[u] ≤ 𝓤[v]
  rw [fine,← same]
  exact @nhdsSet_diagonal_le_uniformity X v
abbrev FineCompletenessCriterion := @p338_l03 -- 338:3-4 | Completeness transfers upwards to the compatible diagonal structure.

theorem p338_l04 : UniformlyCompletable (ℝ → ℕ) ∧
    ¬ UniformityLaws (DiagonalFilter (ℝ → ℕ)) :=
  ⟨p337_l55_realcompact problem_8_6_8.1,
    fun laws => problem_8_6_8.2 (problem_11_1_107_b laws)⟩
abbrev UniformlyCompletableWithoutDiagonalUniformity := p338_l04 -- 338:4-5 | The realcompact power of the naturals is nonnormal.

theorem p336_l12 : ∃ U : ℕ → Set (ℝ × ℝ), (∀ n, U n ∈ DiagonalFilter ℝ) ∧
    (⋂ n, U n) ∉ DiagonalFilter ℝ := by
  let U := fun n : ℕ => {p : ℝ × ℝ | dist p.1 p.2 < 1 / ((n:ℝ) + 1)}
  refine ⟨U,fun n => ?_,fun near => ?_⟩
  · apply (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhdsSet.mpr
    rintro ⟨x,y⟩ (same : x = y)
    change dist x y < 1 / ((n:ℝ) + 1)
    rw [same,dist_self]; positivity
  have atZero := mem_nhdsSet_iff_forall.mp near ((0:ℝ),0) rfl
  have line : Continuous (fun y : ℝ => ((0:ℝ),y)) := continuous_const.prodMk continuous_id
  apply not_isOpen_singleton (0:ℝ)
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  have along : (fun y : ℝ => ((0:ℝ),y)) ⁻¹' (⋂ n, U n) ∈ 𝓝 0 := (line.tendsto 0) atZero
  apply mem_of_superset along
  intro y member
  change ((0:ℝ),y) ∈ ⋂ n, U n at member
  have zero : dist (0:ℝ) y ≤ 0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => le_of_lt (mem_iInter.mp member n))
  exact (dist_eq_zero.mp (le_antisymm zero dist_nonneg)).symm
abbrev InfiniteIntersectionMayLoseDiagonalNeighborhood := p336_l12 -- 336:12-13 | Shrinking metric strips have only the diagonal in common.

def allCoversUniform (X : Type*) [UniformSpace X] :=
  ∀ C : Set (Set X), (∀ A ∈ C, IsOpen A) → ⋃₀ C = univ → UniformCover C

theorem problem_14_4_2 [UniformSpace X] (covers : allCoversUniform X) : CompleteSpace X := by
  refine ⟨fun {F} cauchy => ?_⟩
  haveI := cauchy.1
  by_contra noLimit
  have miss (x : X) : ∃ S ∈ F, x ∉ closure S := by
    by_contra! adherent
    exact noLimit ⟨x,le_nhds_of_cauchy_adhp cauchy
      (clusterPt_iff_forall_mem_closure.mpr adherent)⟩
  choose S member outside using miss
  obtain ⟨U,entourage,refines⟩ := covers (range fun x => (closure (S x))ᶜ)
    (by rintro _ ⟨x,rfl⟩; exact isClosed_closure.isOpen_compl)
    (eq_univ_of_forall fun x => ⟨_,mem_range_self x,outside x⟩)
  obtain ⟨A,large,small⟩ := (cauchy_iff.mp cauchy).2 U entourage
  obtain ⟨x,hit⟩ := Filter.nonempty_of_mem large
  obtain ⟨_,⟨y,rfl⟩,inside⟩ := refines x
  obtain ⟨z,first,second⟩ := Filter.nonempty_of_mem (inter_mem large (member y))
  exact inside (small ⟨hit,first⟩) (subset_closure second)
abbrev UniformOpenCoversForceCompleteness := @problem_14_4_2 -- 338:41-42 | A Cauchy filter missing all cluster points contradicts a uniform complementary cover. | cauchy_iff,clusterPt_iff_forall_mem_closure

theorem theorem_14_4_2 [TopologicalSpace X] (para : RegularParacompact X) :
    @CompleteSpace X (LargestUniformity para) :=
  @problem_14_4_2 X (LargestUniformity para) (fun _ => corollary_14_4_2 para)
abbrev ParacompactFineComplete := @theorem_14_4_2 -- 338:7-23 | Apply the uniform-cover completeness criterion.
theorem p338_l06 [TopologicalSpace X] (para : RegularParacompact X) : UniformlyCompletable X :=
  ⟨_,rfl,theorem_14_4_2 para⟩
abbrev ParacompactUniformlyCompletable := @p338_l06 -- 338:6 | The largest uniformity supplies a compatible completion-free structure.
theorem p338_l24 [PseudoMetricSpace X] : RegularParacompact X :=
  ⟨inferInstance,inferInstance⟩
abbrev SemimetricParacompact := @p338_l24 -- 338:24-26 | Every pseudometric space admits locally finite open refinements. | Metric.instParacompactSpace

theorem p338_l26 [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] :
    RegularParacompact X := by
  classical
  refine ⟨inferInstance,⟨?_⟩⟩
  intro I U opened covers
  cases isEmpty_or_nonempty X with
  | inl empty =>
    exact ⟨I,U,opened,covers,fun x => isEmptyElim x,fun i => ⟨i,Subset.rfl⟩⟩
  | inr nonempty =>
    choose index hit using iUnion_eq_univ_iff.mp covers
    choose F near closed inside using fun x =>
      exists_mem_nhds_isClosed_subset ((opened _).mem_nhds (hit x))
    obtain ⟨a,coversInterior⟩ := isLindelof_univ.indexed_countable_subcover
      (fun x => interior (F x)) (fun _ => isOpen_interior)
      (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
    let V := fun n => U (index (a n)) \ ⋃ m ∈ Finset.range n, F (a m)
    have openV : ∀ n, IsOpen (V n) := fun _ =>
      (opened _).sdiff (isClosed_biUnion_finset fun _ _ => closed _)
    have hits (x : X) : ∃ n, x ∈ F (a n) := by
      obtain ⟨n,member⟩ := mem_iUnion.mp (coversInterior (mem_univ x))
      exact ⟨n,interior_subset member⟩
    have full : ⋃ n, V n = univ := by
      refine iUnion_eq_univ_iff.mpr fun x => ⟨Nat.find (hits x),inside _ (Nat.find_spec (hits x)),?_⟩
      intro earlier
      obtain ⟨m,less,member⟩ := mem_iUnion₂.mp earlier
      exact Nat.find_min (hits x) (Finset.mem_range.mp less) member
    have finite : LocallyFinite V := by
      intro x
      obtain ⟨m,member⟩ := mem_iUnion.mp (coversInterior (mem_univ x))
      refine ⟨F (a m),mem_interior_iff_mem_nhds.mp member,(finite_Iic m).subset ?_⟩
      rintro n ⟨y,hy,earlier⟩
      exact le_of_not_gt fun less => hy.2 (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr less,earlier⟩)
    exact ⟨range V,Subtype.val,forall_subtype_range_iff.mpr openV,
      by rw [iUnion_subtype,biUnion_range,full],finite.on_range,
      forall_subtype_range_iff.mpr fun n => ⟨_,sdiff_subset⟩⟩
abbrev RegularLindelofParacompact := @p338_l26 -- 338:26-28 | Enumerate closed neighborhood shrinkings and remove earlier closed pieces. | IsLindelof.indexed_countable_subcover

theorem p338_l32 [u : UniformSpace X] (covers : allCoversUniform X) :
    RegularParacompact X := by
  refine ⟨inferInstance,⟨?_⟩⟩
  intro I U opened full
  obtain ⟨V,entourage,refines⟩ := covers (range U)
    (by rintro _ ⟨i,rfl⟩; exact opened i) (by rw [sUnion_range,full])
  obtain ⟨d,weaker,member⟩ := lemma_11_5_2 entourage
  let gauge : Gauge u := ⟨d,weaker⟩
  let project : X → GaugeCopy gauge := fun x => x
  have cont : Continuous project :=
    (continuous_apply gauge).comp theorem_11_5_3.uniformContinuous.continuous
  obtain ⟨ε,positive,small⟩ := (@example_11_1_1 X d).mem_iff.mp member
  let balls := fun x : GaugeCopy gauge => Metric.ball x ε
  have cover : ⋃ x, balls x = univ := iUnion_eq_univ_iff.mpr
    fun x => ⟨x,Metric.mem_ball_self positive⟩
  obtain ⟨J,W,openW,coversW,finite,inside⟩ :=
    ParacompactSpace.locallyFinite_refinement _ balls (fun _ => Metric.isOpen_ball) cover
  refine ⟨J,fun j => project ⁻¹' W j,fun j => (openW j).preimage cont,
    by rw [← preimage_iUnion,coversW,preimage_univ],finite.preimage_continuous cont,?_⟩
  intro j
  obtain ⟨x,subset⟩ := inside j
  obtain ⟨_,⟨i,rfl⟩,contains⟩ := refines x
  refine ⟨i,fun y hit => contains (small ?_)⟩
  exact (dist_comm x (project y)).trans_lt (Metric.mem_ball.mp (subset hit))
abbrev UniformOpenCoversForceParacompactness := @p338_l32 -- 338:31-34 | Pull a locally finite refinement back from a single coarser pseudometric controlling the chosen entourage. | LocallyFinite.preimage_continuous
theorem problem_14_4_3 [TopologicalSpace X] (bounded : Pseudocompact X)
    (para : RegularParacompact X) : CompactSpace X :=
  @problem_11_3_22_b X (LargestUniformity para) (theorem_14_4_2 para) bounded
abbrev PseudocompactParacompactIsCompact := @problem_14_4_3 -- 338:43-44 | Pseudocompactness gives total boundedness in the complete largest structure.
theorem problem_14_4_101 :
    IsTopologicalAddGroup (ℝ → ℝ) ∧ ¬ RegularParacompact (ℝ → ℝ) :=
  ⟨Chapter12.problem_12_1_122.1,fun para =>
    Chapter12.problem_12_1_122.2.2.2.1 (corollary_14_4_1 para).1⟩
abbrev RealPowerGroupNotParacompact := problem_14_4_101 -- 338:45-46 | An additive power of the real line fails normality.

def problem_14_4_105_u (X : Type*) [t : TopologicalSpace X] (u : UniformSpace X) :=
  u.toTopologicalSpace = t ∧ ∀ f : C(X,ℝ), UniformContinuous[u,inferInstance] f
abbrev RealUniform := @problem_14_4_105_u -- 339:8-10 | A compatible structure controlling every continuous real function.
def problem_14_4_105_star (X : Type*) [t : TopologicalSpace X] (u : UniformSpace X) :=
  u.toTopologicalSpace = t ∧ ∀ f ∈ BoundedContinuousFunctions X, UniformContinuous[u,inferInstance] f
abbrev BoundedRealUniform := @problem_14_4_105_star -- 339:8-10 | Restrict the test family to bounded continuous real functions.
theorem problem_14_4_106_a [TopologicalSpace X] [CompletelyRegularSpace X] :
    RealUniform X (RealUniformity X) := ⟨example_11_4_4_b,realTestUniform⟩
abbrev RealTestsGiveRealUniformity := @problem_14_4_106_a -- 339:17 | The initial structure from all continuous real functions controls them.
theorem problem_14_4_106_b [TopologicalSpace X] [T35Space X] :
    BoundedRealUniform X (BetaUniformity X) :=
  ⟨example_11_4_2_topology,fun f => (problem_11_4_111 f).mpr⟩
abbrev BetaControlsBoundedRealTests := @problem_14_4_106_b -- 339:17 | The compactification uniformity controls all bounded tests.
theorem problem_14_4_106_c [TopologicalSpace X] (para : RegularParacompact X) :
    RealUniform X (LargestUniformity para) :=
  ⟨rfl,fun f => corollary_14_4_3 para f.continuous⟩
abbrev FineControlsRealTests := @problem_14_4_106_c -- 339:17-18 | On a paracompact space all continuous real tests are uniform in the largest structure.
theorem problem_14_4_105 :
    BoundedRealUniform ℝ (BetaUniformity ℝ) ∧ ¬ RealUniform ℝ (BetaUniformity ℝ) := by
  refine ⟨problem_14_4_106_b,fun all => ?_⟩
  obtain ⟨bound,upper⟩ := ((problem_11_4_111 (ContinuousMap.id ℝ)).mp (all.2 _)).1
  exact (lt_add_one bound).not_ge (upper ⟨bound+1,rfl⟩)
abbrev BoundedTestsDoNotControlAllTests := problem_14_4_105 -- 339:11-16 | The real identity is unbounded, so fails the beta-uniform test.
theorem problem_14_4_105_semimetric [d : PseudoMetricSpace X]
    (bounded : BoundedRealUniform X d.toUniformSpace) : RealUniform X d.toUniformSpace :=
  ⟨rfl,fun f => problem_8_5_116_uniform (problem_8_5_116_bounded bounded.2) f⟩
abbrev BoundedTestsSufficeForSemimetrics := @problem_14_4_105_semimetric -- 339:12-14 | In a pseudometric uniformity the bounded tests do suffice.
theorem problem_14_4_107 :
    ∃ (A : Type) (u : UniformSpace A), @RealUniform A u.toTopologicalSpace u ∧
      ¬ @CompleteSpace A u ∧ ¬ @allCoversUniform A u := by
  obtain ⟨A,u,incomplete,uniform⟩ := problem_11_4_102_b
  exact ⟨A,u,⟨rfl,fun f => uniform f f.continuous⟩,incomplete,
    fun covers => incomplete (@problem_14_4_2 A u covers)⟩
abbrev RealUniformNeedNotBeComplete := problem_14_4_107 -- 339:19-21 | The incomplete example also fails the open-cover condition.

end Wilansky.TopologyForAnalysis.Chapter14
