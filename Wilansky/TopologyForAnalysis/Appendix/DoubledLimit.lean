import Wilansky.TopologyForAnalysis.Appendix.MapSubspaces
import Mathlib.Topology.GDelta.MetrizableSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter05

private abbrev LimitSequence := ↥ReciprocalSpace
local notation "Double" => Option LimitSequence
local instance : TopologicalSpace Double := DuplicatedPointTopology tip
local instance : T1Space Double := p387_l41.1
local instance : CompactSpace LimitSequence := isCompact_iff_compactSpace.mp
  reciprocalLimit.isCompact_insert_range

private theorem chartAt {X : Type*} [TopologicalSpace X] [T1Space X] (tip : X) (p : Option X) :
    letI := DuplicatedPointTopology tip
    ∃ chart : X → Option X, IsOpenEmbedding chart ∧ p ∈ range chart := by
  classical
  letI := DuplicatedPointTopology tip
  let foldTip (q : Option X) := q.getD tip
  let endpoint := if p = none then none else some tip
  have folds : foldTip endpoint = tip := by unfold endpoint; split <;> rfl
  let chart := fun x : X => if x = tip then endpoint else some x
  have sectionLaw (x : X) : foldTip (chart x) = x := by
    by_cases equal : x = tip
    · simp [chart,equal,folds]
    · rw [show chart x = some x from if_neg equal]; rfl
  refine ⟨chart,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨?_,Function.LeftInverse.injective (show Function.LeftInverse foldTip chart from sectionLaw),?_⟩,
    foldTip p,?_⟩
  · apply continuous_def.mpr
    rintro U ⟨V,opened,includes,extra,ordinary⟩
    have inside : chart ⁻¹' U ⊆ V := by
      intro x hit
      change chart x ∈ U at hit
      rw [← sectionLaw x]
      cases h : chart x with
      | none => exact extra (h ▸ hit)
      | some y => exact includes y (h ▸ hit)
    have outside (x : X) (member : x ∈ V) (different : x ≠ tip) :
        x ∈ chart ⁻¹' U := by
      simpa [chart,different] using ordinary x member different
    by_cases hit : tip ∈ chart ⁻¹' U
    · have same : chart ⁻¹' U = V := Subset.antisymm inside fun x member => by
        by_cases equal : x = tip
        · exact equal.symm ▸ hit
        · exact outside x member equal
      rwa [same]
    · have same : chart ⁻¹' U = V \ {tip} := Subset.antisymm
        (fun x member => ⟨inside member,fun eq => hit ((show x = tip from eq) ▸ member)⟩)
        (fun x member => outside x member.1 member.2)
      rw [same]
      exact opened.sdiff isClosed_singleton
  · intro V opened
    have returns (q : Option X) (hit : q ∈ chart '' V) : foldTip q ∈ V := by
      obtain ⟨x,member,rfl⟩ := hit
      rwa [sectionLaw]
    exact ⟨V,opened,fun x => returns (some x),returns none,
      fun x member different => ⟨x,member,if_neg different⟩⟩
  · cases p with
    | none => simp [foldTip,chart,endpoint]
    | some x => by_cases equal : x = tip <;> simp [foldTip,chart,endpoint,equal]

theorem p381_l51 : (∀ p : Double, ∃ U : Set Double, IsOpen U ∧ p ∈ U ∧ T4Space U) ∧
    ¬ T2Space Double := by
  refine ⟨fun p => ?_,p387_l41.2.1⟩
  obtain ⟨chart,embeds,hit⟩ := chartAt tip p
  haveI : MetrizableSpace (range chart) :=
    embeds.isEmbedding.toHomeomorph.symm.isEmbedding.metrizableSpace
  exact ⟨_,embeds.isOpen_range,hit,inferInstance⟩
abbrev DoubledLimitLocallyNormalHausdorffButNotHausdorff := p381_l51

theorem p381_l61 : TotallyDisconnectedSpace Double ∧ ¬ T2Space Double := by
  have small : ReciprocalSpace.Countable := (countable_range reciprocal).insert _
  haveI : TotallyDisconnectedSpace LimitSequence :=
    totallyDisconnectedSpace_subtype_iff.mpr small.isTotallyDisconnected
  let foldTip (p : Double) := p.getD tip
  have continuous : Continuous foldTip := by
    apply continuous_def.mpr
    exact fun U opened => ⟨U,opened,fun _ hit => hit,fun hit => hit,fun _ hit _ => hit⟩
  refine ⟨⟨fun S _ connected => ?_⟩,p387_l41.2.1⟩
  apply connected.isDiscrete_iff_subsingleton.mp
  apply Set.Finite.isDiscrete
  have single := (connected.image _ continuous.continuousOn).subsingleton
  apply ((single.finite.image some).insert none).subset
  intro p member
  cases p with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x,⟨some x,member,rfl⟩,rfl⟩
abbrev DoubledLimitTotallyDisconnectedButNotHausdorff := p381_l61

private theorem duplicateLocallyCompact {X : Type*} [TopologicalSpace X] [T1Space X]
    [LocallyCompactSpace X] (x : X) : @LocallyCompactSpace (Option X) (DuplicatedPointTopology x) := by
  letI := DuplicatedPointTopology x
  constructor
  intro p U near
  obtain ⟨chart,embeds,a,rfl⟩ := chartAt x p
  obtain ⟨K,around,inside,compact⟩ := local_compact_nhds (embeds.continuous.continuousAt near)
  exact ⟨_,embeds.isOpenMap.image_mem_nhds around,image_subset_iff.mpr inside,
    compact.image embeds.continuous⟩

theorem p385_l76 : LocallyCompactSpace Double ∧ TotallyDisconnectedSpace Double ∧
    T1Space Double ∧ ¬ ZeroDimensional Double :=
  ⟨duplicateLocallyCompact tip,p381_l61.1,inferInstance,p387_l43⟩
abbrev DoubledLimitLocallyCompactWithoutClopenBasis := p385_l76

open Chapter04 Chapter08 Chapter14

private theorem nonisolatedBetaPoint : ∃ x : Beta ℕ, ¬ IsOpen ({x} : Set (Beta ℕ)) := by
  obtain ⟨x,outside⟩ := betaNatOutside
  refine ⟨x,fun opened => ?_⟩
  obtain ⟨_,hit,member⟩ := mem_closure_iff_nhds.mp (etaDense x) _
    (opened.mem_nhds (mem_singleton x))
  exact outside ((mem_singleton_iff.mp hit) ▸ member)

private theorem duplicateUnique (x : Beta ℕ) :
    @UniqueSequences (Option (Beta ℕ)) (DuplicatedPointTopology x) := by
  letI := DuplicatedPointTopology x
  haveI := problem_4_1_118_a x
  haveI := (example_14_1_1 (X := ℕ)).1
  let foldPoint (p : Option (Beta ℕ)) := p.getD x
  have regular : Continuous foldPoint := by
    apply continuous_def.mpr
    exact fun U opened => ⟨U,opened,fun _ hit => hit,fun hit => hit,fun _ hit _ => hit⟩
  -- The projection stabilizes in βℕ; a neighborhood then excludes the other copy.
  intro u p q first second
  have stable (a : Option (Beta ℕ)) (limit : Tendsto u atTop (𝓝 a)) :
      ∀ᶠ n in atTop, u n = a := by
    have fixed : ∀ᶠ n in atTop, (u n).getD x = a.getD x :=
      theorem_14_1_5_a (foldPoint ∘ u) (foldPoint a) ((regular.tendsto a).comp limit)
    cases a with
    | none =>
      have avoid : ∀ᶠ n in atTop, u n ≠ some x :=
        limit.eventually (eventually_mem_set.mpr (isOpen_compl_singleton.mem_nhds
          (show none ∈ ({some x}ᶜ : Set (Option (Beta ℕ))) by simp)))
      filter_upwards [fixed,avoid] with n equal different
      cases h : u n with
      | none => rfl
      | some y =>
        rw [h] at equal different
        exact (different (congrArg some (show y = x from equal))).elim
    | some y =>
      have avoid : ∀ᶠ n in atTop, u n ≠ none :=
        limit.eventually (eventually_mem_set.mpr (isOpen_compl_singleton.mem_nhds
          (show some y ∈ ({none}ᶜ : Set (Option (Beta ℕ))) by simp)))
      filter_upwards [fixed,avoid] with n equal different
      cases h : u n with
      | none => exact (different h).elim
      | some b =>
        rw [h] at equal
        exact congrArg some (show b = y from equal)
  obtain ⟨n,left,right⟩ := ((stable p first).and (stable q second)).exists
  exact left.symm.trans right

theorem p354_l106 : ∃ (X : Type) (_ : TopologicalSpace X), UniqueSequences X ∧
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ ¬ IsCompact (A ∩ B) := by
  obtain ⟨x,nonisolated⟩ := nonisolatedBetaPoint
  exact ⟨Option (Beta ℕ),DuplicatedPointTopology x,duplicateUnique x,
    (problem_5_4_115_b x nonisolated).2⟩
abbrev UniqueLimitsDoNotPreserveCompactIntersections := p354_l106

theorem p365_l74 : ∃ (X : Type) (_ : TopologicalSpace X), LocallyCompactSpace X ∧
    UniqueSequences X ∧ ¬ CompactSetsClosed X := by
  obtain ⟨x,nonisolated⟩ := nonisolatedBetaPoint
  letI := DuplicatedPointTopology x
  haveI := duplicateLocallyCompact x
  exact ⟨Option (Beta ℕ),DuplicatedPointTopology x,inferInstance,duplicateUnique x,
    fun kc => problem_4_1_118_b x nonisolated (problem_8_1_7 kc)⟩
abbrev LocallyCompactUniqueLimitsNeedNotGiveKC := p365_l74

theorem p381_l67 : ∃ (X : Type) (_ : TopologicalSpace X), LocallyCompactSpace X ∧
    UniqueSequences X ∧ ¬ T2Space X := by
  obtain ⟨X,t,localSpace,unique,failure⟩ := p365_l74
  exact ⟨X,t,localSpace,unique,fun _ => failure example_5_4_4_a⟩
abbrev LocallyCompactUniqueLimitsNeedNotGiveHausdorff := p381_l67

end Wilansky.TopologyForAnalysis.Appendix
