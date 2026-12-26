import Wilansky.TopologyForAnalysis.Chapter08.Recovery
import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Filter Chapter03 Chapter04 Chapter05
variable {X : Type*} [TopologicalSpace X] {z : Beta ℕ}

def problem_8_3_102_def (z : Beta ℕ) := insert z (range eta)
abbrev AddedNaturalPoint := problem_8_3_102_def

theorem problem_8_3_103_count (z : Beta ℕ) : (AddedNaturalPoint z).Countable :=
  (countable_range _).insert _
abbrev OneExtraNaturalPointCountable := problem_8_3_103_count

theorem problem_8_3_102 (outside : z ∉ range eta) : NormalSpace (AddedNaturalPoint z) := by
  haveI := (problem_8_3_103_count z).to_subtype
  exact theorem_5_3_5.1
abbrev OneExtraNaturalPointNormal := @problem_8_3_102

def added (z : Beta ℕ) : AddedNaturalPoint z := ⟨z,mem_insert _ _⟩
def naturalIn (z : Beta ℕ) : ℕ → AddedNaturalPoint z := liftTo (subset_insert z _)

theorem problem_8_3_103_seq (outside : z ∉ range eta) :
    IsSeqClosed (range (naturalIn z)) ∧ ¬ IsClosed (range (naturalIn z)) := by
  have missing : added z ∉ range (naturalIn z) := by
    rintro ⟨x,equal⟩; exact outside ⟨x,congrArg Subtype.val equal⟩
  constructor
  · intro u y inside limit
    choose a agrees using inside
    rcases y.property with equal | ⟨n,equal⟩
    · apply False.elim
      apply theorem_8_3_2_b outside a
      rw [← equal]
      exact ((continuous_subtype_val.tendsto y).comp limit).congr'
        (.of_forall fun n => congrArg Subtype.val (agrees n).symm)
    · exact ⟨n,Subtype.ext equal⟩
  · intro closed
    exact missing (closed.closure_subset (liftDense (subset_insert z _) etaDense (added z)))
abbrev NaturalCopySequentiallyClosedNotClosed := @problem_8_3_103_seq

theorem problem_8_3_103_a (outside : z ∉ range eta) : ¬ FirstCountableAt (added z) := by
  intro small
  obtain ⟨u,inside,limit⟩ := (theorem_3_1_1 small).mp
    (liftDense (subset_insert z _) etaDense (added z))
  obtain ⟨x,equal⟩ := (problem_8_3_103_seq outside).1 inside limit
  exact outside ⟨x,congrArg Subtype.val equal⟩
abbrev AddedNaturalPointNotFirstCountable := @problem_8_3_103_a

theorem problem_8_3_103_b (outside : z ∉ range eta) : Pseudofinite (AddedNaturalPoint z) := by
  intro K compact
  let A := (Subtype.val : AddedNaturalPoint z → Beta ℕ) '' K
  have small : IsCompact A := compact.image continuous_subtype_val
  have included : A ⊆ insert z (range eta) := by
    rintro _ ⟨p,_,rfl⟩; exact p.property
  by_cases finite : (eta ⁻¹' A).Finite
  · have short : A.Finite := ((finite.image eta).insert z).subset (by
      intro a hit
      rcases included hit with equal | ⟨n,rfl⟩
      · exact Or.inl equal
      · exact Or.inr ⟨n,hit,rfl⟩)
    exact short.of_finite_image Subtype.val_injective.injOn
  let enumeration := Set.Infinite.natEmbedding (eta ⁻¹' A) finite
  let u : ℕ → ℕ := Subtype.val ∘ enumeration
  have distinct : Function.Injective u := Subtype.val_injective.comp enumeration.injective
  apply False.elim
  apply theorem_8_3_2_b outside u
  apply tendsto_def.mpr
  intro N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.mp near
  have trace : eta '' (eta ⁻¹' (A \ U)) = A \ U := by
    apply image_preimage_eq_of_subset
    rintro a ⟨hit,absent⟩
    rcases included hit with equal | old
    · exact (absent (equal.symm ▸ member)).elim
    · exact old
  have few : (eta ⁻¹' (A \ U)).Finite := IsCompact.finite_of_discrete
    (etaEmbedding.isCompact_iff.mpr (by rw [trace]; exact small.diff opened))
  have avoid := (distinct.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (show ∀ᶠ n in cofinite, n ∉ eta ⁻¹' (A \ U) from few.compl_mem_cofinite)
  exact avoid.mono fun k absent => inside (show eta (u k) ∈ U by
    by_contra missing
    exact absent ⟨(enumeration k).property,missing⟩)
abbrev OneExtraPointPseudofinite := @problem_8_3_103_b

theorem problem_8_3_103_c (outside : z ∉ range eta) : ¬ LocallyCompactSpace (AddedNaturalPoint z) := by
  intro localSpace
  haveI := (problem_8_3_103_count z).to_subtype
  haveI := problem_5_4_202 (X := ↥(AddedNaturalPoint z))
  exact problem_8_3_103_a outside inferInstance
abbrev OneExtraPointNotLocallyCompact := @problem_8_3_103_c

theorem problem_8_3_103_d (outside : z ∉ range eta) : ¬ KSpace (AddedNaturalPoint z) := by
  intro coherent
  haveI := problem_8_1_115_a (problem_8_3_103_b outside)
  exact (problem_8_3_103_seq outside).2 (isClosed_discrete _)
abbrev OneExtraPointNotKSpace := @problem_8_3_103_d

theorem problem_8_5_110 (outside : z ∉ range eta) :
    EquivalentOver (Subtype.val : AddedNaturalPoint z → Beta ℕ) eta ∧
      ¬ Nonempty (↥(AddedNaturalPoint z) ≃ₜ ℕ) := by
  refine ⟨(example_8_5_3 (subset_insert z _)).2.2,?_⟩
  rintro ⟨change⟩
  haveI := change.isEmbedding.discreteTopology
  exact (problem_8_3_103_seq outside).2 (isClosed_discrete _)
abbrev SameBetaAsNaturalsNotHomeomorphic := @problem_8_5_110

theorem problem_8_3_118 (outside : z ∉ range eta) :
    IsGδ ({added z} : Set (AddedNaturalPoint z)) ∧
    ¬ IsGδ ({eta (added z)} : Set (Beta (↥(AddedNaturalPoint z)))) := by
  have small : IsGδ ({added z} : Set (AddedNaturalPoint z)) := by
    haveI := (problem_8_3_103_count z).to_subtype
    simpa using (Set.to_countable ({added z}ᶜ : Set (AddedNaturalPoint z))).isGδ_compl
  obtain ⟨change,agrees⟩ := (problem_8_5_110 outside).1
  refine ⟨small,fun delta => problem_8_3_112 outside ?_⟩
  have equality : change ⁻¹' {eta (added z)} = {z} := by
    ext y
    change change y = eta (added z) ↔ y = z
    rw [← show change z = eta (added z) from congrFun agrees (added z),change.injective.eq_iff]
  rw [← equality]; exact delta.preimage change.continuous
abbrev GDeltaPointNeedNotStayGDeltaInBeta := @problem_8_3_118

theorem problem_8_3_119_note :
    ∃ D : Set (Beta ℕ), (∀ x : D, IsGδ ({x} : Set D)) ∧
      Nonempty (Beta ℕ ≃ₜ Beta (↥D)) ∧ ¬ Nonempty (↥D ≃ₜ ℕ) := by
  obtain ⟨z,outside⟩ := betaNatOutside
  haveI := (problem_8_3_103_count z).to_subtype
  obtain ⟨⟨h,_⟩,distinct⟩ := problem_8_5_110 outside
  refine ⟨AddedNaturalPoint z,fun x => ?_,⟨h⟩,distinct⟩
  simpa using (Set.to_countable ({x}ᶜ : Set (AddedNaturalPoint z))).isGδ_compl
abbrev SingletonGDeltaNotEnoughForBetaRecovery := problem_8_3_119_note

theorem problem_8_3_124 :
    ∃ D : Set (Beta ℕ), (inferInstance : TopologicalSpace (↥D)) ≠ ⊥ ∧
      ∀ A : Set D, IsCompact A ↔ @IsCompact _ ⊥ A := by
  obtain ⟨z,outside⟩ := betaNatOutside
  refine ⟨AddedNaturalPoint z,fun equal => ?_,fun A => ?_⟩
  · haveI : DiscreteTopology (↥(AddedNaturalPoint z)) := ⟨equal⟩
    exact (problem_8_3_103_seq outside).2 (isClosed_discrete _)
  · constructor
    · intro compact
      have finite := problem_8_3_103_b outside A compact
      letI : TopologicalSpace (↥(AddedNaturalPoint z)) := ⊥
      exact finite.isCompact
    · intro compact
      have finite : A.Finite := by
        letI : TopologicalSpace (↥(AddedNaturalPoint z)) := ⊥
        haveI : DiscreteTopology (↥(AddedNaturalPoint z)) := ⟨rfl⟩
        exact compact.finite_of_discrete
      exact finite.isCompact
abbrev DistinctTopologiesWithSameCompactSets := problem_8_3_124

theorem problem_8_3_124_connected :
    ∃ D : Set (Beta ℕ), (inferInstance : TopologicalSpace (↥D)) ≠ ⊥ ∧
      ∀ A : Set D, (IsCompact A ∧ IsPreconnected A) ↔
        (@IsCompact _ ⊥ A ∧ @IsPreconnected _ ⊥ A) := by
  obtain ⟨D,different,same⟩ := problem_8_3_124
  refine ⟨D,different,fun A => ?_⟩
  constructor
  · rintro ⟨compact,connected⟩
    have finite : A.Finite := by
      have discreteCompact := (same A).mp compact
      letI : TopologicalSpace (↥D) := ⊥
      haveI : DiscreteTopology (↥D) := ⟨rfl⟩
      exact discreteCompact.finite_of_discrete
    have single := connected.isDiscrete_iff_subsingleton.mp finite.isDiscrete
    exact ⟨(same A).mp compact,@Set.Subsingleton.isPreconnected _ ⊥ _ single⟩
  · rintro ⟨compact,connected⟩
    have single : A.Subsingleton := by
      letI : TopologicalSpace (↥D) := ⊥
      haveI : DiscreteTopology (↥D) := ⟨rfl⟩
      exact connected.subsingleton
    exact ⟨(same A).mpr compact,single.isPreconnected⟩
abbrev DistinctTopologiesWithSameCompactConnectedSets := problem_8_3_124_connected

theorem problem_8_3_106 [T35Space X] : SigmaCompactSpace X ↔
    FSigmaSet (range (eta (X := X))) := by
  rw [← isSigmaCompact_univ_iff,etaEmbedding.isSigmaCompact_iff,image_univ]
  constructor
  · rintro ⟨K,compact,covers⟩
    refine ⟨range K,countable_range _,?_,by rwa [sUnion_range]⟩
    rintro _ ⟨n,rfl⟩; exact (compact n).isClosed
  · rintro ⟨family,small,closed,covers⟩
    exact covers ▸ isSigmaCompact_sUnion_of_isCompact small (fun A hit => (closed A hit).isCompact)
abbrev SigmaCompactExactlyFSigmaInBeta := @problem_8_3_106

theorem problem_8_5_8 (outside : z ∉ range eta) :
    let D : Set (Beta ℕ) := {z}ᶜ
    LocallyCompactSpace D ∧ T2Space D ∧ EquivalentOver (eta (X := ↥D)) ((↑) : D → OnePoint D) := by
  intro D
  have inside : range eta ⊆ D := by rintro _ hit equal; exact outside (equal ▸ hit)
  obtain ⟨h,agrees⟩ := (example_8_5_3 inside).2.2
  let restore := OnePoint.equivOfIsEmbeddingOfRangeEq z (Subtype.val : D → Beta ℕ)
    IsEmbedding.subtypeVal Subtype.range_coe
  exact ⟨isOpen_compl_singleton.locallyCompactSpace,inferInstance,
    h.symm.trans restore.symm,funext fun x => (congrArg restore.symm
      ((congrArg h.symm (congrFun agrees x).symm).trans (h.symm_apply_apply _))).trans
      (restore.symm_apply_apply (x : OnePoint D))⟩
abbrev PuncturedBetaHasOnePointBeta := @problem_8_5_8

theorem problem_8_4_103 {A : Set X} (large : A.Infinite) :
    letI : TopologicalSpace X := .cofinite
    CompactSpace A ∧ Dense A ∧ Compactification (Subtype.val : A → X) := by
  letI : TopologicalSpace X := .cofinite
  have dense : Dense A := (problem_5_4_12_hint large).1
  haveI : CompactSpace X := isCompact_univ_iff.mp (problem_5_4_14 _)
  exact ⟨isCompact_iff_compactSpace.mp (problem_5_4_14 _),dense,p172_l05 dense⟩
abbrev InfiniteCofiniteSubspacesDenseCompact := @problem_8_4_103

end Wilansky.TopologyForAnalysis.Chapter08
