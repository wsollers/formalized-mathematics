import Laures.ABasicCourseInTopology.Chapter08.Sheets
import Laures.ABasicCourseInTopology.Chapter05.Actions
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter08 Set Bundle Topology

variable {X B T F : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace F] {p : X → B}

def p190_l16 (projection : C(X,B)) (along : C(T,B)) (base : T) :
    Fiber (BaseChange projection along) base ≃ₜ Fiber projection (along base) where
  toFun pair := ⟨pair.val.val.2, pair.val.property.symm.trans (congrArg along pair.property)⟩
  invFun point := ⟨⟨(base,point.val),point.property.symm⟩,rfl⟩
  left_inv pair := Subtype.ext (Subtype.ext (Prod.ext pair.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
abbrev FiberOfBaseChange := @p190_l16

def p191_l06 (base : B) : Fiber (Prod.fst : B × F → B) base ≃ₜ F where
  toFun point := point.val.2
  invFun value := ⟨(base,value),rfl⟩
  left_inv point := Subtype.ext (Prod.ext point.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _
abbrev ProductFiber := @p191_l06

abbrev definition_9_1_1 (F : Type*) [TopologicalSpace F] (p : X → B) :=
  IsHomeomorphicTrivialFiberBundle F p
abbrev TrivialProjection := @definition_9_1_1

theorem p191_l13 : TrivialProjection F p ↔
    ∃ comparison : X ≃ₜ FiberProduct (ContinuousMap.const B ()) (ContinuousMap.const F ()),
      ∀ point, (comparison point).val.1 = p point := by
  let product := example_2_2_7_product (ContinuousMap.const B ()) (ContinuousMap.const F ())
  constructor
  · rintro ⟨chart,over⟩
    exact ⟨chart.trans product.symm,over⟩
  · rintro ⟨comparison,over⟩
    exact ⟨comparison.trans product,over⟩
abbrev TrivialExactlyOverPoint := @p191_l13

def globalChart (chart : X ≃ₜ B × F) (over : ∀ point, (chart point).1 = p point) :
    Trivialization F p where
  toOpenPartialHomeomorph := chart.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun point _ := over point

theorem p191_l22 (left right : X ≃ₜ B × F)
    (overLeft : ∀ point, (left point).1 = p point)
    (overRight : ∀ point, (right point).1 = p point) :
    ∃ change : (B × F) ≃ₜ (B × F), (∀ point, change (right point) = left point) ∧
      (∀ pair, (change pair).1 = pair.1) ∧ Continuous (fun pair => (change pair).2) := by
  refine ⟨right.symm.trans left,fun point => by simp,?_,(right.symm.trans left).continuous.snd⟩
  intro pair
  change (left (right.symm pair)).1 = pair.1
  rw [overLeft,← overRight,right.apply_symm_apply]
abbrev GlobalChartDifference := @p191_l22

local instance forwardTopology : TopologicalSpace (F ≃ₜ F) :=
  TopologicalSpace.induced Chapter05.forgetHomeo inferInstance

def p193_l15 (target source : Trivialization F p) :
    C(↥(target.baseSet ∩ source.baseSet), F ≃ₜ F) where
  toFun base := source.coordChangeHomeomorph target base.property.2 base.property.1
  continuous_toFun := by
    apply Chapter05.autContinuous.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    let coordinates (pair : ↥(target.baseSet ∩ source.baseSet) × F) := (pair.1.val,pair.2)
    have inTarget (pair) : coordinates pair ∈ source.target := source.mem_target.mpr pair.1.property.2
    have continuousPoint := source.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (show Continuous coordinates from (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      inTarget
    refine (target.toOpenPartialHomeomorph.continuousOn.comp_continuous continuousPoint ?_).snd
    intro pair
    rw [Function.comp_apply,target.mem_source,source.proj_symm_apply (inTarget pair)]
    exact pair.1.property.1
abbrev TransitionFunction := @p193_l15

def p192_l04 (left right : X ≃ₜ B × F)
    (overLeft : ∀ point, (left point).1 = p point)
    (overRight : ∀ point, (right point).1 = p point) : C(B,F ≃ₜ F) := by
  let target := globalChart left overLeft
  let source := globalChart right overRight
  have inside (base : B) : base ∈ target.baseSet ∩ source.baseSet := ⟨trivial,trivial⟩
  exact (TransitionFunction target source).comp
    ⟨fun base => ⟨base,inside base⟩, continuous_id.subtype_mk inside⟩
abbrev ContinuousFamilyOfSymmetries := @p192_l04

-- `continuousInverse` added because of Errata Laures-027.
theorem p192_l07_corrected [LocallyCompactSpace F] (change : C(B,F ≃ₜ F))
    (continuousInverse : Continuous (fun base => (change base).symm)) :
    ∃ twist : B × F ≃ₜ B × F, ∀ base value, twist (base,value) = (base,change base value) := by
  refine ⟨{ toFun := fun pair => (pair.1,change pair.1 pair.2)
            invFun := fun pair => (pair.1,(change pair.1).symm pair.2)
            left_inv := fun pair => Prod.ext rfl ((change pair.1).symm_apply_apply pair.2)
            right_inv := fun pair => Prod.ext rfl ((change pair.1).apply_symm_apply pair.2)
            continuous_toFun := continuous_fst.prodMk (Chapter04.corollary_4_4_9.comp
              ((Chapter05.autContinuous.mp change.continuous).prodMap continuous_id))
            continuous_invFun := continuous_fst.prodMk (Chapter04.corollary_4_4_9.comp
              ((Chapter05.autContinuous.mp continuousInverse).prodMap continuous_id)) },fun _ _ => rfl⟩
abbrev TwistWithContinuousInverse := @p192_l07_corrected

theorem p192_l15 [Nonempty F] (trivialization : TrivialProjection F p) :
    ∃ sectionMap : C(B,X), ∀ base, p (sectionMap base) = base := by
  obtain ⟨chart,over⟩ := trivialization
  let value := Classical.arbitrary F
  refine ⟨⟨fun base => chart.symm (base,value),
    chart.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩,fun base => ?_⟩
  change p (chart.symm (base,value)) = base
  rw [← over,chart.apply_symm_apply]
abbrev ConstantCoordinateSection := @p192_l15

def definition_9_1_4 (F : Type*) [TopologicalSpace F] (p : X → B) :=
  ∀ base : B, ∃ chart : Trivialization F p, base ∈ chart.baseSet
abbrev LocallyTrivial := @definition_9_1_4

theorem locallyTrivialContinuous (localProducts : LocallyTrivial F p) : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro point
  obtain ⟨chart,inside⟩ := localProducts (p point)
  exact chart.continuousAt_proj (chart.mem_source.mpr inside)

theorem example_9_1_5_trivial (trivialization : TrivialProjection F p) : LocallyTrivial F p := by
  obtain ⟨chart,over⟩ := trivialization
  exact fun _ => ⟨globalChart chart over,mem_univ _⟩
abbrev TrivialImpliesLocal := @example_9_1_5_trivial

theorem example_9_1_5_covering (covering : Covering p) (base : B) :
    DiscreteTopology (Fiber p base) ∧ ∃ neighborhood : Set B, base ∈ neighborhood ∧
      IsOpen neighborhood ∧ TrivialProjection (Fiber p base) (neighborhood.restrictPreimage p) := by
  obtain ⟨_,discrete,region,inside,openRegion,chart,over⟩ := p162_l23 covering base
  exact ⟨discrete,region,inside,openRegion,chart,fun point => Subtype.ext (over point)⟩
abbrev DiscreteLocalProducts := @example_9_1_5_covering

def definition_9_1_6 (charts : Set (Trivialization F p)) :=
  ∀ base : B, ∃ chart ∈ charts, base ∈ chart.baseSet
abbrev IsAtlas := @definition_9_1_6

theorem p192_l37 : LocallyTrivial F p ↔ ∃ charts : Set (Trivialization F p), IsAtlas charts :=
  ⟨fun localProducts => ⟨univ,fun base => (localProducts base).imp fun _ inside =>
    ⟨mem_univ _,inside⟩⟩,fun ⟨_,cover⟩ base => (cover base).imp fun _ member => member.2⟩
abbrev AtlasCriterion := @p192_l37

end Laures.ABasicCourseInTopology.Chapter09
