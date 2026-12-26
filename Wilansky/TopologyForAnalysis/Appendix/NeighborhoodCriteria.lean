import Wilansky.TopologyForAnalysis.Chapter04.RegularOpens
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter11.Chains
import Wilansky.TopologyForAnalysis.Chapter14.Separation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem p370_l94 [NormalSpace Y] {f : X → Y} (initial : IsInducing f)
    (onto : Function.Surjective f) : NormalSpace X := by
  constructor
  intro A B closedA closedB disjoint
  obtain ⟨C,closedC,rfl⟩ := initial.isClosed_iff.mp closedA
  obtain ⟨D,closedD,rfl⟩ := initial.isClosed_iff.mp closedB
  have apart : Disjoint C D := by
    apply disjoint_left.mpr
    intro y left right
    obtain ⟨x,rfl⟩ := onto y
    exact disjoint_left.mp disjoint (show x ∈ f ⁻¹' C from left) right
  obtain ⟨U,V,openU,openV,containsC,containsD,separated⟩ :=
    normal_separation closedC closedD apart
  exact ⟨_,_,openU.preimage initial.continuous,openV.preimage initial.continuous,
    preimage_mono containsC,preimage_mono containsD,separated.preimage f⟩
abbrev InitialSurjectionsReflectNormality := @p370_l94

theorem p372_l61 (ranges : ∀ f : C(X,ℝ), f ∈ BoundedContinuousFunctions X →
    IsCompact (range f)) : Pseudocompact X := by
  intro f
  let test : C(X,ℝ) := ⟨fun x => 1 / (1 + |f x|),
    continuous_const.div (continuous_const.add f.continuous.abs) (fun x => by positivity)⟩
  have bounded : test ∈ BoundedContinuousFunctions X := by
    refine ⟨⟨1,?_⟩,⟨0,?_⟩⟩
    · rintro _ ⟨x,rfl⟩
      change 1 / (1 + |f x|) ≤ 1
      exact (div_le_iff₀ (by positivity : 0 < 1 + |f x|)).mpr (by linarith [abs_nonneg (f x)])
    · rintro _ ⟨x,rfl⟩
      change 0 ≤ 1 / (1 + |f x|)
      positivity
  cases isEmpty_or_nonempty X with
  | inl empty =>
    exact ⟨⟨0,by rintro _ ⟨x,_⟩; exact isEmptyElim x⟩,
      ⟨0,by rintro _ ⟨x,_⟩; exact isEmptyElim x⟩⟩
  | inr inhabited =>
    obtain ⟨_,⟨x,rfl⟩,least⟩ := (ranges test bounded).exists_isLeast (range_nonempty test)
    have bound (y : X) : |f y| ≤ |f x| := by
      have compared : 1 / (1 + |f x|) ≤ 1 / (1 + |f y|) := least (mem_range_self y)
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at compared
      linarith
    refine ⟨⟨|f x|,?_⟩,⟨-|f x|,?_⟩⟩
    · rintro _ ⟨y,rfl⟩
      exact (abs_le.mp (bound y)).2
    · rintro _ ⟨y,rfl⟩
      exact (abs_le.mp (bound y)).1
abbrev CompactRangesOfBoundedRealTestsSuffice := @p372_l61

theorem p375_l16 [ExtremallyDisconnected X] (basis : Semiregular X) : RegularSpace X := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U near
  obtain ⟨V,regular,member,smaller⟩ := basis.mem_nhds_iff.mp near
  have opened := regularOpenIsOpen regular
  have equal : closure V = V :=
    (ExtremallyDisconnected.open_closure _ opened).interior_eq.symm.trans regular
  exact ⟨V,opened.mem_nhds member,closure_eq_iff_isClosed.mp equal,smaller⟩
abbrev SemiregularWithOpenClosuresIsRegular := @p375_l16

theorem p375_l51 (localBasis : ∀ x : X, ∃ S ∈ 𝓝 x, IsClosed S ∧ RegularSpace S) :
    RegularSpace X := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U near
  obtain ⟨S,around,closed,regular⟩ := localBasis x
  let point : S := ⟨x,mem_of_mem_nhds around⟩
  obtain ⟨K,nearK,closedK,small⟩ := exists_mem_nhds_isClosed_subset
    (continuous_subtype_val.continuousAt (x := point) near)
  obtain ⟨V,nearV,trace⟩ := (mem_nhds_subtype S point K).mp nearK
  refine ⟨Subtype.val '' K,mem_of_superset (inter_mem nearV around) ?_,
    closed.isClosedMap_subtype_val _ closedK,image_subset_iff.mpr small⟩
  exact fun y member => ⟨⟨y,member.2⟩,trace member.1,rfl⟩
abbrev ClosedRegularNeighborhoodsGiveRegularity := @p375_l51

theorem p379_l10 {B : Set (Set X)} (small : B.Countable) (refines : Pseudobase B) :
    SeparableSpace X := by
  haveI := small.to_subtype
  choose representative belongs using fun U : B => (refines.1 U U.property).2
  refine ⟨⟨range representative,countable_range _,dense_iff_inter_open.mpr ?_⟩⟩
  intro U opened inhabited
  obtain ⟨V,listed,smaller⟩ := refines.2 U opened inhabited
  exact ⟨_,smaller (belongs ⟨V,listed⟩),mem_range_self _⟩
abbrev CountablePseudobaseGivesSeparability := @p379_l10

theorem p381_l82 (localBasis : ∀ x : X, ∃ S ∈ 𝓝 x, IsClosed S ∧ T2Space S) :
    T2Space X := by
  apply t2Space_iff_nhds.mpr
  intro x y different
  obtain ⟨S,around,closed,separated⟩ := localBasis x
  by_cases member : y ∈ S
  · let left : S := ⟨x,mem_of_mem_nhds around⟩
    let right : S := ⟨y,member⟩
    obtain ⟨U,V,nearU,nearV,apart⟩ :=
      t2_separation_nhds (show left ≠ right from fun equal => different (congrArg Subtype.val equal))
    obtain ⟨A,nearA,traceA⟩ := (mem_nhds_subtype S left U).mp nearU
    obtain ⟨B,nearB,traceB⟩ := (mem_nhds_subtype S right V).mp nearV
    refine ⟨A ∩ S,inter_mem nearA around,B,nearB,disjoint_left.mpr ?_⟩
    intro z hit inB
    exact disjoint_left.mp apart (show (⟨z,hit.2⟩ : S) ∈ U from traceA hit.1) (traceB inB)
  · exact ⟨S,around,Sᶜ,closed.isOpen_compl.mem_nhds member,disjoint_compl_right⟩
abbrev ClosedHausdorffNeighborhoodsGiveHausdorff := @p381_l82

theorem p382_l57 (localBasis : ∀ x : X, ∃ S ∈ 𝓝 x, IsClosed S ∧ T3Space S) :
    T3Space X := by
  haveI : T2Space X := p381_l82 fun x => by
    obtain ⟨S,near,closed,regular⟩ := localBasis x
    exact ⟨S,near,closed,inferInstance⟩
  refine @T3Space.mk X _ inferInstance (p375_l51 fun x => ?_)
  obtain ⟨S,near,closed,regular⟩ := localBasis x
  exact ⟨S,near,closed,inferInstance⟩
abbrev ClosedTThreeNeighborhoodsGiveTThree := @p382_l57

theorem p384_l31 : ∃ S : Set (Chapter10.SummableSpace ℕ),
    Bornology.IsBounded S ∧ ¬ TotallyBounded S := by
  obtain ⟨spokes,bounded,failure⟩ := Chapter11.problem_11_3_205_b
  exact ⟨spokes,Chapter11.problem_11_3_203_a bounded,failure⟩
abbrev BoundedNormedSubsetNeedNotBeTotallyBounded := p384_l31

end Wilansky.TopologyForAnalysis.Appendix
