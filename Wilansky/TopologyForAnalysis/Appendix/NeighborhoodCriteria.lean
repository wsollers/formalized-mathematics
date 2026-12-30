import Wilansky.TopologyForAnalysis.Chapter04.RegularOpens
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter08.AbsoluteClosedness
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

-- The added point sees the positive half of every sufficiently late row.
-- Closing a tail adds zeros, but none of those zeros is interior.
open Chapter08 in
theorem p382_l46 : ∃ t : TopologicalSpace (Option (ℕ × ℝ)),
    @T2Space _ t ∧ @Semiregular _ t ∧ ¬ @T3Space _ t := by
  let tail (n : ℕ) := Ici n ×ˢ Ioi (0 : ℝ)
  let F : Filter (ℕ × ℝ) := atTop ×ˢ 𝓟 (Ioi (0 : ℝ))
  have basis (U : Set (ℕ × ℝ)) : U ∈ F ↔ ∃ n, tail n ⊆ U := by
    unfold F
    rw [Filter.mem_prod_iff]
    constructor
    · rintro ⟨A,large,B,positive,inside⟩
      obtain ⟨n,beyond⟩ := mem_atTop_sets.mp large
      exact ⟨n,fun y h => inside ⟨beyond _ (mem_Ici.mp h.1),mem_principal.mp positive h.2⟩⟩
    · rintro ⟨n,inside⟩
      exact ⟨_,Ici_mem_atTop n,_,mem_principal_self _,inside⟩
  have opened (n : ℕ) : IsOpen (tail n) := (isOpen_discrete _).prod isOpen_Ioi
  have boundary (n : ℕ) : closure (tail n) = Ici n ×ˢ Ici (0 : ℝ) := by
    unfold tail
    rw [closure_prod_eq,isClosed_Ici.closure_eq,closure_Ioi]
  letI := filterExtension F
  have embedded : IsEmbedding (some : ℕ × ℝ → Option (ℕ × ℝ)) :=
    specialEmbedding (· ∈ F) univ_mem (fun _ _ => inter_mem)
      (fun _ _ inside near => mem_of_superset near inside)
  let patch (A : Set (ℕ × ℝ)) := insert none (some '' A)
  have trace (A) : some ⁻¹' patch A = A := by ext; simp [patch]
  have neighborhood (n : ℕ) : patch (tail n) ∈ 𝓝 none := by
    have good : IsOpen (patch (tail n)) := ⟨by rw [trace]; exact opened n,
      fun _ => (basis _).mpr ⟨n,(trace _).ge⟩⟩
    exact good.mem_nhds (mem_insert _ _)
  refine ⟨filterExtension F,filterExtensionHausdorff F ?_,?_,?_⟩
  · rintro ⟨m,r⟩
    refine ⟨_,(basis _).mpr ⟨m+1,Subset.rfl⟩,opened (m+1),?_⟩
    rw [boundary]
    exact fun hit => Nat.not_succ_le_self m (mem_Ici.mp hit.1)
  · apply isTopologicalBasis_of_isOpen_of_nhds (fun _ member => regularOpenIsOpen member)
    rintro (_|⟨m,r⟩) U hit good
    · obtain ⟨n,inside⟩ := (basis _).mp (good.2 hit)
      let K := patch (closure (tail n))
      have closed : IsClosed K := by
        refine isOpen_compl_iff.mp ⟨?_,fun miss => (miss (mem_insert _ _)).elim⟩
        rw [preimage_compl,show some ⁻¹' K = closure (tail n) from trace _]
        exact isClosed_closure.isOpen_compl
      have near : K ∈ 𝓝 none := mem_of_superset (neighborhood n)
        (insert_subset_insert (image_mono subset_closure))
      refine ⟨_,problem_4_1_107_a closed,mem_interior_iff_mem_nhds.mpr near,?_⟩
      rintro (_|x) member
      · exact hit
      have small : some ⁻¹' interior K ⊆ interior (closure (tail n)) :=
        interior_maximal ((preimage_mono interior_subset).trans (trace _).le)
          (isOpen_interior.preimage embedded.continuous)
      have positive := small (show x ∈ some ⁻¹' interior K from member)
      rw [boundary,interior_prod_eq,interior_Ici (a := (0 : ℝ))] at positive
      exact inside ⟨interior_subset positive.1,positive.2⟩
    · have row : IsOpen ({m} ×ˢ (univ : Set ℝ)) := (isOpen_discrete _).prod isOpen_univ
      obtain ⟨K,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset
        ((good.1.inter row).mem_nhds (x := (m,r)) ⟨hit,rfl,trivial⟩)
      have lifted : IsClosed (some '' K) := by
        refine isOpen_compl_iff.mp ⟨?_,fun _ => (basis _).mpr ⟨m+1,?_⟩⟩
        · rwa [preimage_compl,preimage_image_eq K (Option.some_injective _),isOpen_compl_iff]
        rw [preimage_compl,preimage_image_eq K (Option.some_injective _)]
        intro y late member
        have same : y.1 = m := (inside member).2.1
        exact Nat.not_succ_le_self m ((show m+1 ≤ y.1 from late.1).trans_eq same)
      have around : IsOpen (some '' interior K) :=
        ⟨by rw [preimage_image_eq _ (Option.some_injective _)]; exact isOpen_interior,by simp⟩
      refine ⟨_,problem_4_1_107_a lifted,interior_maximal (image_mono interior_subset) around
        (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr near)),interior_subset.trans ?_⟩
      rintro _ ⟨y,member,rfl⟩
      exact (inside member).1
  · intro regular
    obtain ⟨K,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset (neighborhood 0)
    obtain ⟨U,smaller,good,hit⟩ := mem_nhds_iff.mp near
    obtain ⟨n,late⟩ := (basis _).mp (good.2 hit)
    have trapped : closure (tail n) ⊆ some ⁻¹' patch (tail 0) :=
      (closure_minimal (late.trans (preimage_mono smaller))
        (closed.preimage embedded.continuous)).trans (preimage_mono inside)
    rw [boundary,trace] at trapped
    have atZero : (n,(0 : ℝ)) ∈ tail 0 :=
      trapped ⟨mem_Ici.mpr le_rfl,mem_Ici.mpr le_rfl⟩
    exact lt_irrefl (0 : ℝ) (mem_Ioi.mp atZero.2)
abbrev SemiregularHausdorffNotRegular := p382_l46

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
