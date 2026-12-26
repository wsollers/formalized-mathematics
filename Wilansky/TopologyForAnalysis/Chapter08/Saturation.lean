import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter05.LocalCardinals

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Filter Cardinal Chapter02 Chapter03 Chapter05
open scoped Cardinal
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem problem_8_3_113_a {M : Type*} [MetricSpace M] [SeparableSpace M]
    [LocallyCompactSpace M] : Hemicompact M := problem_8_1_125
abbrev SeparableLocallyCompactMetricsHemicompact := @problem_8_3_113_a

theorem problem_8_3_113_b {z : Beta ℕ} (outside : z ∉ range eta) :
    let D : Set (Beta ℕ) := {z}ᶜ
    LocallyCompactSpace D ∧ SeparableSpace D ∧ T2Space D ∧ ¬ SigmaCompactSpace D := by
  intro D
  have inside : range eta ⊆ D := by rintro _ hit equal; exact outside (equal ▸ hit)
  refine ⟨isOpen_compl_singleton.locallyCompactSpace,
    SeparableSpace.of_denseRange _ (liftDense inside etaDense),inferInstance,fun sigma => ?_⟩
  have delta := problem_5_3_105 (G := D) isOpen_compl_singleton (IsLindelof.of_coe)
  exact problem_8_3_112 outside (by simpa [D] using delta)
abbrev SeparableLocallyCompactPunctureNotSigmaCompact := @problem_8_3_113_b

def problem_8_3_202_def (U : Set X) := IsOpen U ∧ ∀ x ∉ U, ¬ IsOpen (insert x U)
abbrev SaturatedOpen := @problem_8_3_202_def

theorem problem_8_3_202_criterion (U : Set X) :
    SaturatedOpen U ↔ IsOpen U ∧ ∀ x : ↥(Uᶜ), ¬ IsOpen ({x} : Set (↥(Uᶜ))) := by
  constructor
  · rintro ⟨opened,maximal⟩
    refine ⟨opened,fun x isolated => ?_⟩
    obtain ⟨V,openV,single⟩ := isOpen_induced_iff.mp isolated
    have equality : insert x.val U = V ∪ U := by
      ext y
      by_cases hit : y ∈ U
      · simp [hit]
      have condition := Set.ext_iff.mp single (⟨y,hit⟩ : ↥(Uᶜ))
      change y ∈ V ↔ (⟨y,hit⟩ : ↥(Uᶜ)) = x at condition
      simp only [mem_insert_iff,mem_union,condition,Subtype.ext_iff]
    exact maximal x.val x.property (equality.symm ▸ openV.union opened)
  · rintro ⟨opened,noIsolated⟩
    refine ⟨opened,fun x outside larger => noIsolated ⟨x,outside⟩ ?_⟩
    have equality : (Subtype.val : ↥(Uᶜ) → X) ⁻¹' insert x U = {⟨x,outside⟩} := by
      ext y; simp [Subtype.ext_iff,show y.val ∉ U from y.property]
    exact equality ▸ larger.preimage continuous_subtype_val
abbrev SaturationMeansComplementWithoutIsolatedPoints := @problem_8_3_202_criterion

theorem problem_8_3_202_line (U : Set ℝ) :
    SaturatedOpen U ↔ IsOpen U ∧ ∀ x : ↥(Uᶜ), ¬ IsOpen ({x} : Set (↥(Uᶜ))) :=
  problem_8_3_202_criterion U
abbrev SaturationOnLine := problem_8_3_202_line

theorem problem_8_3_202_plane (U : Set (ℝ × ℝ)) :
    SaturatedOpen U ↔ IsOpen U ∧ ∀ x : ↥(Uᶜ), ¬ IsOpen ({x} : Set (↥(Uᶜ))) :=
  problem_8_3_202_criterion U
abbrev SaturationOnPlane := problem_8_3_202_plane

theorem problem_8_3_202_general [T35Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] :
    SaturatedOpen (range (eta (X := X))) := by
  have opened := problem_8_3_105.mp (inferInstance : LocallyCompactSpace X)
  have delta := problem_5_3_105 opened (isLindelof_range etaContinuous)
  refine ⟨opened,fun z outside larger => problem_8_3_112_general outside ?_⟩
  have equality : {z} = (range eta)ᶜ ∩ insert z (range eta) := by
    ext y; simp only [mem_singleton_iff,mem_inter_iff,mem_compl_iff,mem_insert_iff]
    exact ⟨by rintro rfl; exact ⟨outside,.inl rfl⟩,fun hit => hit.2.resolve_right hit.1⟩
  rw [equality]; exact delta.inter larger.isGδ
abbrev LocallyCompactSigmaCompactCopySaturated := @problem_8_3_202_general

theorem problem_8_3_202_nat : SaturatedOpen (range (eta (X := ℕ))) := problem_8_3_202_general
abbrev NaturalCopySaturated := problem_8_3_202_nat

theorem problem_8_3_203_a [SeparableSpace X] {D : Set X} (dense : Dense D) (small : D.Countable)
    (first : ∀ x ∈ D, FirstCountableAt x) : ∃ B : Set (Set X), B.Countable ∧ Pseudobase B := by
  haveI := small.to_subtype
  choose basis countable localBasis using fun x : D => (p047_l27 _).mp (first x x.property)
  refine ⟨⋃ x : D, interior '' basis x,countable_iUnion (fun x => (countable x).image _),?_,?_⟩
  · intro U member
    obtain ⟨x,V,hit,rfl⟩ := mem_iUnion.mp member
    exact ⟨isOpen_interior,⟨x,mem_interior_iff_mem_nhds.mpr ((localBasis x).1 _ hit)⟩⟩
  · intro U opened inhabited
    obtain ⟨x,belongs,hit⟩ := dense.inter_open_nonempty _ opened inhabited
    let index : D := ⟨x,hit⟩
    obtain ⟨V,member,inside⟩ := (localBasis index).2 U (opened.mem_nhds belongs)
    exact ⟨interior V,mem_iUnion.mpr ⟨index,mem_image_of_mem _ member⟩,interior_subset.trans inside⟩
abbrev DenseCountableLocalBasesGivePseudobase := @problem_8_3_203_a

theorem problem_8_3_203_b :
    SeparableSpace (Beta ℕ) ∧ (∀ n : ℕ, FirstCountableAt (eta n)) ∧
    ¬ SecondCountableTopology (Beta ℕ) := by
  obtain ⟨z,outside⟩ := betaNatOutside
  exact ⟨SeparableSpace.of_denseRange _ etaDense,fun n => problem_8_3_117 inferInstance,
    fun _ => theorem_8_3_2_a outside inferInstance⟩
abbrev BetaNaturalsNotSecondCountable := problem_8_3_203_b

private theorem characterBound {x : X} {y : Y}
    (transfer : ∀ B, LocalBase x B → ∃ D, LocalBase y D ∧ #D ≤ #B) :
    PointCharacter y ≤ PointCharacter x := by
  apply le_csInf
  · exact ⟨_,(𝓝 x).sets,⟨fun _ member => member,fun U near => ⟨U,near,Subset.rfl⟩⟩,rfl⟩
  · rintro _ ⟨B,basis,rfl⟩
    obtain ⟨D,valid,bound⟩ := transfer B basis
    have estimate : PointCharacter y ≤ #D := csInf_le (OrderBot.bddBelow _) ⟨D,valid,rfl⟩
    exact estimate.trans bound

theorem denseCharacter [RegularSpace Y] {e : X → Y} (embedding : IsEmbedding e)
    (dense : DenseRange e) (x : X) : PointCharacter x = PointCharacter (e x) := by
  refine le_antisymm (characterBound ?_) (characterBound fun B basis =>
    ⟨_,transferCharacter embedding dense basis,mk_image_le⟩)
  intro B basis
  refine ⟨(fun V => e ⁻¹' V) '' B,⟨?_,?_⟩,mk_image_le⟩
  · rintro _ ⟨V,member,rfl⟩; exact embedding.continuous.continuousAt (basis.1 _ member)
  · intro U near
    rw [embedding.isInducing.nhds_eq_comap x] at near
    obtain ⟨V,around,inside⟩ := near
    obtain ⟨W,member,smaller⟩ := basis.2 V around
    exact ⟨_,mem_image_of_mem _ member,(preimage_mono smaller).trans inside⟩

theorem problem_8_3_209 [T35Space X] (x : X) : PointCharacter x = PointCharacter (eta x) :=
  denseCharacter etaEmbedding etaDense x
abbrev BetaPreservesCharacter := @problem_8_3_209

theorem problem_8_3_209_weight {z : Beta ℕ} (outside : z ∉ range eta) :
    PointWeight (added z) ≠ PointWeight (eta (added z)) := by
  obtain ⟨⟨family,opened,small,cut⟩,fails⟩ := problem_8_3_118 outside
  have estimate : PointWeight (added z) ≤ #family :=
    csInf_le (OrderBot.bddBelow _) ⟨family,opened,cut.symm,rfl⟩
  have bound : PointWeight (added z) ≤ ℵ₀ := estimate.trans (le_aleph0_iff_set_countable.mpr small)
  intro equal
  rw [equal] at bound
  let p := eta (added z)
  let sizes := {n : Cardinal.{0} | ∃ U : Set (Set (Beta (↥(AddedNaturalPoint z)))),
    (∀ V ∈ U, IsOpen V) ∧ ⋂₀ U = {p} ∧ #U = n}
  have inhabited : sizes.Nonempty := by
    let U := {V | IsOpen V ∧ p ∈ V}
    refine ⟨_,U,fun _ member => member.1,?_,rfl⟩
    ext y
    refine ⟨fun hit => ?_,fun same => mem_sInter.mpr fun _ member =>
      (show y = p from same).symm ▸ member.2⟩
    by_contra different
    exact mem_sInter.mp hit {y}ᶜ ⟨isOpen_compl_singleton,Ne.symm different⟩ rfl
  obtain ⟨U,valid,intersection,size⟩ := (show sInf sizes ∈ sizes from csInf_mem inhabited)
  exact fails ⟨U,valid,le_aleph0_iff_set_countable.mp (size.le.trans bound),intersection.symm⟩
abbrev BetaCanIncreasePointWeight := @problem_8_3_209_weight

end Wilansky.TopologyForAnalysis.Chapter08
