import Laures.ABasicCourseInTopology.Chapter08.Fullness

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology Chapter05
universe u v
variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X] {p : X → B}
  (coveringMap : Covering p) (H : Subgroup (Deck p))

theorem theorem_8_5_6_free [ConnectedSpace X] (coveringMap : Covering p) :
    IsCancelSMul (Deck p) X :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x fixesPoint => deckDeterminedAt coveringMap x fixesPoint
abbrev FreeDeckAction := @theorem_8_5_6_free

theorem theorem_8_5_6_quotient [ConnectedSpace X] (coveringMap : Covering p) (H : Subgroup (Deck p)) :
    IsQuotientCoveringMap (project H (X := X)) H where
  __ := p096_l26 H
  toContinuousConstSMul := ⟨fun g => g.val.val.continuous⟩
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨U,openChart,insideChart,injectiveOnChart⟩ := coveringMap.isLocalHomeomorph.isLocallyInjective x
    refine ⟨U,openChart.mem_nhds insideChart,?_⟩
    rintro g ⟨_,⟨y,pointInChart,rfl⟩,translateInChart⟩
    exact Subtype.ext (deckDeterminedAt coveringMap y
      (injectiveOnChart translateInChart pointInChart (g.val.property y)) : g.val = 1)
abbrev SubgroupOrbitCover := @theorem_8_5_6_quotient

def intermediateProjection (coveringMap : Covering p) (H : Subgroup (Deck p)) : C(OrbitSpace H X,B) where
  toFun := Quotient.lift p (by rintro x y ⟨g,rfl⟩; exact g.val.property y)
  continuous_toFun := (p096_l26 H).continuous_iff.mpr coveringMap.continuous

private lemma orbitSheets {b : B} {U : Set B} (baseInDomain : b ∈ U) (connectedDomain : IsPathConnected U)
    (coveringMap : Covering p) (H : Subgroup (Deck p)) (sheets : Sheets p U (Fiber p b)) :
    ∃ F : Type v, Nonempty (Sheets (intermediateProjection coveringMap H) U F) := by
  letI : ContinuousConstSMul H X := ⟨fun g => g.val.val.continuous⟩
  let orbitProjection := project H (X := X)
  let basePoint : U := ⟨b,baseInDomain⟩
  let labelOrbit (i : Fiber p b) := orbitProjection (sheets.branch i basePoint)
  let orbitLabels := range labelOrbit
  choose representative representsOrbit using (fun r : orbitLabels => r.property)
  have openProjection : IsOpenMap orbitProjection := isOpenMap_quotient_mk'_mul
  have propagateEquality (i j : Fiber p b) (u v : U)
      (sameOrbit : orbitProjection (sheets.branch i u) = orbitProjection (sheets.branch j u)) :
      orbitProjection (sheets.branch i v) = orbitProjection (sheets.branch j v) := by
    letI := isPathConnected_iff_pathConnectedSpace.mp connectedDomain
    obtain ⟨g,agreeAtPoint⟩ := Quotient.exact sameOrbit
    have agreeEverywhere := coveringMap.eq_of_comp_eq
      (g.val.val.continuous.comp (sheets.continuousBranch j)) (sheets.continuousBranch i)
      (funext fun y => (g.val.property _).trans ((sheets.over j y).trans (sheets.over i y).symm)) u agreeAtPoint
    exact Quotient.sound ⟨g,congrFun agreeEverywhere v⟩
  refine ⟨↥orbitLabels,⟨⟨fun r => orbitProjection ∘ sheets.branch (representative r),
    fun r => (p096_l26 H).continuous.comp (sheets.continuousBranch (representative r)),
    fun r => openProjection.comp (sheets.openBranch (representative r)),
    fun r point => sheets.over (representative r) point,?_⟩⟩⟩
  intro z u
  obtain ⟨x,rfl⟩ := (p096_l26 H).surjective z
  intro overPoint
  obtain ⟨i,branchValue,_⟩ := sheets.unique x u overPoint
  let orbit : orbitLabels := ⟨labelOrbit i,i,rfl⟩
  refine ⟨orbit,(propagateEquality (representative orbit) i basePoint u (representsOrbit orbit)).trans
    (congrArg orbitProjection branchValue),fun otherOrbit otherBranch => ?_⟩
  exact Subtype.ext ((representsOrbit otherOrbit).symm.trans
    (propagateEquality (representative otherOrbit) i u basePoint
      (otherBranch.trans (congrArg orbitProjection branchValue.symm))))

-- Local path-connectedness is assumed for `X` only because of Errata Laures-025.
theorem theorem_8_5_6_factor [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (coveringMap : Covering p) (H : Subgroup (Deck p)) :
    Covering (intermediateProjection coveringMap H) ∧ intermediateProjection coveringMap H ∘ project H = p := by
  refine ⟨fun b => ?_,rfl⟩
  obtain ⟨U,baseInDomain,openDomain,⟨sheets⟩⟩ := sheetsAt coveringMap b
  by_cases fiberInhabited : Nonempty (Fiber p b)
  · let i := fiberInhabited.some
    let basePoint : U := ⟨b,baseInDomain⟩
    obtain ⟨W,⟨openPatch,inPatch,connectedPatch⟩,patchContained⟩ := (isOpen_isPathConnected_basis (sheets.branch i basePoint)).mem_iff.mp
      ((openDomain.preimage coveringMap.continuous).mem_nhds (by rw [mem_preimage,sheets.over]; exact baseInDomain))
    let V := p '' W
    have inImage : b ∈ V := ⟨sheets.branch i basePoint,inPatch,sheets.over i basePoint⟩
    have openImage := coveringMap.isOpenMap W openPatch
    let includePatch : V → U := fun x => ⟨x.val,(image_subset_iff.mpr patchContained) x.property⟩
    have openInclusion : IsOpenMap includePatch :=
      openDomain.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr openImage.isOpenMap_subtype_val
    let restrictedSheets : Sheets p V (Fiber p b) := {
      branch := fun i => sheets.branch i ∘ includePatch
      continuousBranch := fun i => (sheets.continuousBranch i).comp (continuous_subtype_val.subtype_mk _)
      openBranch := fun i => (sheets.openBranch i).comp openInclusion
      over := fun i u => sheets.over i (includePatch u)
      unique := fun x u projects => sheets.unique x (includePatch u) projects }
    obtain ⟨F,⟨quotientCharts⟩⟩ := orbitSheets inImage (connectedPatch.image coveringMap.continuous) coveringMap H restrictedSheets
    exact quotientCharts.even openImage (intermediateProjection coveringMap H).continuous inImage
  · have emptyPreimage : (intermediateProjection coveringMap H) ⁻¹' U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z
      obtain ⟨x,rfl⟩ := (p096_l26 H).surjective z
      exact fun projectsIntoDomain => fiberInhabited
        ⟨(sheets.unique x ⟨p x,projectsIntoDomain⟩ rfl).choose⟩
    letI : IsEmpty (Fiber (intermediateProjection coveringMap H) b) := ⟨fun x =>
      (eq_empty_iff_forall_notMem.mp emptyPreimage) x.val (show intermediateProjection coveringMap H x.val ∈ U from
        x.property.symm ▸ baseInDomain)⟩
    exact IsEvenlyCovered.of_preimage_eq_empty _ (openDomain.mem_nhds baseInDomain) emptyPreimage
abbrev IntermediateCover := @theorem_8_5_6_factor

theorem p183_l22 [ConnectedSpace B] [LocallyPathConnectedSpace B] [ConnectedSpace X]
    (coveringMap : Covering p) (H : Subgroup (Deck p)) :
    Covering (project H (X := X)) ∧ Covering (intermediateProjection coveringMap H) ∧ intermediateProjection coveringMap H ∘ project H = p :=
  letI := p177_l30 coveringMap
  ⟨(theorem_8_5_6_quotient coveringMap H).isCoveringMap,theorem_8_5_6_factor coveringMap H⟩
abbrev FactorByDeckSubgroup := @p183_l22

end Laures.ABasicCourseInTopology.Chapter08
