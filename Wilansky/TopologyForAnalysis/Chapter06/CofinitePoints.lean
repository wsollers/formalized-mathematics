import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Filter TopologicalSpace Topology Chapter02 Chapter04 Chapter05
variable {X : Type*}

abbrev problem_6_2_108_def (point : X) := nhdsAdjoint point Filter.cofinite
abbrev CofiniteAt := @problem_6_2_108_def

theorem pointSeparated (point : X) : @T2Space X (CofiniteAt point) := by
  letI := CofiniteAt point
  haveI : T1Space X := ⟨fun x => isOpen_compl_iff.mp (fun _ => by
    rw [mem_cofinite,compl_compl]; exact finite_singleton x)⟩
  constructor
  intro x y different
  by_cases exceptional : x = point
  · exact ⟨{y}ᶜ,{y},isOpen_compl_singleton,isOpen_singleton_nhdsAdjoint _
      (different.symm.trans_eq exceptional),different,rfl,disjoint_compl_left⟩
  exact ⟨{x},{x}ᶜ,isOpen_singleton_nhdsAdjoint _ exceptional,isOpen_compl_singleton,
    rfl,different.symm,disjoint_compl_right⟩

theorem problem_6_2_106_b (a b : X) (sequence : ℕ → X) (distinct : Function.Injective sequence) :
    @T2Space X (CofiniteAt a) ∧ @T2Space X (CofiniteAt b) ∧
    Tendsto sequence atTop (@nhds X (CofiniteAt a) a) ∧
    Tendsto sequence atTop (@nhds X (CofiniteAt b) b) := by
  have limit (point : X) : Tendsto sequence atTop (@nhds X (CofiniteAt point) point) := by
    rw [CofiniteAt,problem_6_2_108_def,nhds_nhdsAdjoint_same]
    exact (distinct.tendsto_cofinite.mono_left atTop_le_cofinite).mono_right le_sup_right
  exact ⟨pointSeparated _,pointSeparated _,limit _,limit _⟩
abbrev InjectiveSequenceHasPrescribedLimits := @problem_6_2_106_b

theorem problem_6_2_106_c [Infinite X] {a b : X} (different : a ≠ b) :
    ¬ @T2Space X (CofiniteAt a ⊔ CofiniteAt b) := by
  intro separated
  apply different
  apply problem_6_2_106_a separated Filter.cofinite
  all_goals rw [CofiniteAt,problem_6_2_108_def,nhds_nhdsAdjoint_same]; exact le_sup_right
abbrev CofinitePointsHaveNonHausdorffInf := @problem_6_2_106_c

theorem problem_6_2_108_a (point : X) :
    @CompactSpace X (CofiniteAt point) ∧ @T2Space X (CofiniteAt point) := by
  letI := CofiniteAt point
  refine ⟨⟨isCompact_of_finite_subcover ?_⟩,pointSeparated _⟩
  intro ι cover opened covers
  obtain ⟨index,contains⟩ := mem_iUnion.mp (covers (mem_univ point))
  have finite : (cover index)ᶜ.Finite := opened index contains
  obtain ⟨rest,coversRest⟩ := finite.isCompact.elim_finite_subcover cover opened
    ((subset_univ _).trans covers)
  classical
  refine ⟨insert index rest,fun x _ => ?_⟩
  by_cases covered : x ∈ cover index
  · exact mem_iUnion₂.mpr ⟨index,Finset.mem_insert_self _ _,covered⟩
  obtain ⟨j,member,inside⟩ := mem_iUnion₂.mp (coversRest covered)
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem member,inside⟩
abbrev CofinitePointCompactHausdorff := @problem_6_2_108_a

theorem problem_6_2_108_b (a b : X) (U : Set X) :
    IsOpen[CofiniteAt a ⊔ CofiniteAt b] U ↔ (a ∈ U ∨ b ∈ U → Uᶜ.Finite) := by
  change (a ∈ U → Uᶜ.Finite) ∧ (b ∈ U → Uᶜ.Finite) ↔ _
  exact or_imp.symm
abbrev TwoExceptionalPointsOpenTest := @problem_6_2_108_b
theorem problem_6_2_108_c : ¬ @T2Space ℕ (CofiniteAt 1 ⊔ CofiniteAt 2) :=
  problem_6_2_106_c (by decide : (1:ℕ) ≠ 2)
abbrev TwoExceptionalIntegersNotHausdorff := problem_6_2_108_c

theorem problem_6_2_202_hint {S : Set X} (large : S.Infinite) {x : X} (outside : x ∉ S) :
    @T2Space X (CofiniteAt x) ∧ ¬ IsClosed[CofiniteAt x] S := by
  refine ⟨pointSeparated _,fun closed => ?_⟩
  have finite : Sᶜᶜ.Finite := closed.isOpen_compl outside
  exact large (by simpa using finite)
abbrev CofinitePointPreventsClosedness := @problem_6_2_202_hint

theorem problem_6_2_202 (X : Type*) :
    sSup {t : TopologicalSpace X | @T2Space X t} = .cofinite := by
  refine le_antisymm (sSup_le fun t separated => ?_) ?_
  · letI := t
    haveI : T2Space X := separated
    exact problem_4_1_5
  intro U common
  apply (example_2_1_3 U).mpr
  rcases U.eq_empty_or_nonempty with empty | ⟨x,inU⟩
  · exact .inl empty
  exact .inr ((isOpen_sSup_iff.mp common _ (pointSeparated x)) inU)
abbrev CoarsestCommonHausdorffOpens := problem_6_2_202

private abbrev fork (target : Bool) : TopologicalSpace (Option Bool) :=
  nhdsAdjoint none (pure (some target))

private theorem forkInterior (target : Bool) (S : Set (Option Bool)) :
    (@interior _ (fork target) S).Nonempty ↔ ∃ b, some b ∈ S := by
  letI := fork target
  constructor
  · rintro ⟨_ | b,inside⟩
    · have opened : IsOpen[fork target] (interior S) := isOpen_interior
      have neighbor : some target ∈ interior S := opened inside
      exact ⟨target,interior_subset neighbor⟩
    · exact ⟨b,interior_subset inside⟩
  rintro ⟨b,member⟩
  exact ⟨some b,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset ((isOpen_singleton_nhdsAdjoint _ (Option.some_ne_none b)).mem_nhds rfl)
      (singleton_subset_iff.mpr member))⟩

theorem problem_6_2_113_a : fork true ≠ fork false ∧
    ∀ S, (@interior _ (fork true) S).Nonempty ↔ (@interior _ (fork false) S).Nonempty := by
  refine ⟨?_,fun S => (forkInterior _ S).trans (forkInterior _ S).symm⟩
  intro same
  have opened : IsOpen[fork true] {none,some true} := fun _ => by
    change some true ∈ ({none,some true} : Set (Option Bool)); simp
  rw [same] at opened
  have impossible : some false ∈ ({none,some true} : Set (Option Bool)) := opened (by simp)
  simp at impossible
abbrev DistinctTopologiesDetectSameInteriors := problem_6_2_113_a

theorem problem_6_2_113_b : ¬ Continuous[fork false,fork true] id ∧
    ∀ S, (@interior _ (fork true) S).Nonempty →
      (@interior _ (fork false) (id ⁻¹' S)).Nonempty := by
  refine ⟨fun continuous => ?_,fun S => (problem_6_2_113_a.2 S).mp⟩
  have opened : IsOpen[fork true] {none,some true} := fun _ => by
    change some true ∈ ({none,some true} : Set (Option Bool)); simp
  have pulled : IsOpen[fork false] {none,some true} :=
    (@continuous_def _ _ (fork false) (fork true) id).mp continuous _ opened
  have impossible : some false ∈ ({none,some true} : Set (Option Bool)) := pulled (by simp)
  simp at impossible
abbrev InteriorDetectionWithoutContinuity := problem_6_2_113_b

theorem problem_6_2_114 : fork true ≠ fork false ∧
    ∀ S, @Dense _ (fork true) S ↔ @Dense _ (fork false) S := by
  refine ⟨problem_6_2_113_a.1,fun S => ?_⟩
  have equivalent := not_congr (problem_6_2_113_a.2 Sᶜ)
  simpa only [Set.not_nonempty_iff_eq_empty,interior_eq_empty_iff_dense_compl,
    compl_compl] using equivalent
abbrev DistinctTopologiesDetectSameDensity := problem_6_2_114

theorem problem_6_2_110_a (t u : TopologicalSpace X) (small : @Pseudofinite X t) :
    @Pseudofinite X (t ⊓ u) := by
  intro K compact
  apply small
  simpa only [image_id] using
    @IsCompact.image X X (t ⊓ u) t K id compact (continuous_id_of_le inf_le_left)
abbrev SupInheritsPseudofiniteness := @problem_6_2_110_a

theorem problem_6_2_110_b (t u : TopologicalSpace X) (points : ∀ x : X, @IsGδ X u {x}) :
    ∀ x : X, @IsGδ X (t ⊓ u) {x} := by
  intro x
  exact @IsGδ.preimage X X (t ⊓ u) u id {x} (continuous_id_of_le inf_le_right) (points x)
abbrev SupInheritsPointGDelta := @problem_6_2_110_b

abbrev refinedReal := CocountableTopology ℝ ⊓ (inferInstance : TopologicalSpace ℝ)
theorem problem_6_2_110_c : @Pseudofinite ℝ refinedReal ∧ ∀ x : ℝ, @IsGδ ℝ refinedReal {x} :=
  ⟨problem_6_2_110_a _ _ (problem_5_4_106_f ℝ),problem_6_2_110_b _ _ fun _ =>
    isClosed_singleton.isGδ⟩
abbrev CocountableRealCompactSetsAndPoints := problem_6_2_110_c

end Wilansky.TopologyForAnalysis.Chapter06
