import Laures.ABasicCourseInTopology.Chapter09.Atlases
import Mathlib.Topology.FiberBundle.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Topology Bundle Chapter02

variable {ι B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]

structure Cocycle (ι B G : Type*) [TopologicalSpace B] [Group G] [TopologicalSpace G] where
  patch : ι → Set B
  isOpen : ∀ index, IsOpen (patch index)
  covers : ∀ base, ∃ index, base ∈ patch index
  change : ι → ι → B → G
  continuous : ∀ left right, ContinuousOn (change left right) (patch left ∩ patch right)
  diagonal : ∀ index, ∀ base ∈ patch index, change index index base = 1
  compose : ∀ left middle right, ∀ base ∈ patch left ∩ patch middle ∩ patch right,
    change left middle base * change middle right base = change left right base

variable (data : Cocycle ι B G) (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def p195_l18 : FiberBundleCore ι B F where
  baseSet := data.patch
  isOpen_baseSet := data.isOpen
  indexAt base := (data.covers base).choose
  mem_baseSet_at base := (data.covers base).choose_spec
  coordChange source target base value := data.change target source base • value
  coordChange_self index base inside value := by rw [data.diagonal index base inside,one_smul]
  continuousOn_coordChange source target :=
    ((data.continuous target source).comp continuous_fst.continuousOn
      fun _ inside => ⟨inside.1.2,inside.1.1⟩).smul continuous_snd.continuousOn
  coordChange_comp source middle target base inside value := by
    rw [← mul_smul,data.compose target middle source base ⟨⟨inside.2,inside.1.2⟩,inside.1.1⟩]
abbrev CocycleCore := @p195_l18

abbrev Pieces := Σ index, ↥(data.patch index) × F

def assemble (piece : Pieces data F) : (CocycleCore data F).TotalSpace :=
  (((CocycleCore data F).localTriv piece.1).sourceHomeomorphBaseSetProd.symm piece.2).val

theorem p195_l25 : IsQuotientMap (assemble data F) := by
  let core := CocycleCore data F
  have continuousPiece (index : ι) : Continuous (fun pair => assemble data F ⟨index,pair⟩) :=
    continuous_subtype_val.comp (core.localTriv index).sourceHomeomorphBaseSetProd.symm.continuous
  have openPiece (index : ι) : IsOpenMap (fun pair => assemble data F ⟨index,pair⟩) :=
    (core.localTriv index).open_source.isOpenMap_subtype_val.comp
      (core.localTriv index).sourceHomeomorphBaseSetProd.symm.isOpenMap
  refine (isOpenMap_sigma.mpr openPiece).isQuotientMap
    (continuous_sigma_iff.mpr continuousPiece) ?_
  intro point
  let index := core.indexAt point.1
  let chart := core.localTriv index
  let restricted : chart.source := ⟨point,core.mem_baseSet_at point.1⟩
  exact ⟨⟨index,chart.sourceHomeomorphBaseSetProd restricted⟩,
    congrArg Subtype.val (chart.sourceHomeomorphBaseSetProd.symm_apply_apply restricted)⟩
abbrev AssembleAsQuotient := @p195_l25

theorem p195_l28 (source target : ι) (base : B)
    (inSource : base ∈ data.patch source) (inTarget : base ∈ data.patch target)
    (value other : F) :
    assemble data F ⟨source,⟨base,inSource⟩,value⟩ =
      assemble data F ⟨target,⟨base,inTarget⟩,other⟩ ↔
    data.change target source base • value = other := by
  let core := CocycleCore data F
  let chart := core.localTriv target
  have coordinate (index : ι) (inside : base ∈ data.patch index) (v : F) :
      chart (assemble data F ⟨index,⟨base,inside⟩,v⟩) =
        (base,data.change target index base • v) :=
    Prod.ext rfl (core.coordChange_comp index (core.indexAt base) target base
      ⟨⟨inside,core.mem_baseSet_at base⟩,inTarget⟩ v)
  have equality := chart.toOpenPartialHomeomorph.injOn
  constructor
  · intro same
    have equation := congrArg chart same
    rw [coordinate,coordinate,data.diagonal target base inTarget,one_smul] at equation
    exact (Prod.mk.inj equation).2
  · intro change
    refine equality ?_ ?_ ?_
    · exact inTarget
    · exact inTarget
    change chart (assemble data F ⟨source,⟨base,inSource⟩,value⟩) =
      chart (assemble data F ⟨target,⟨base,inTarget⟩,other⟩)
    rw [coordinate,coordinate,data.diagonal target base inTarget,one_smul,change]
abbrev GluingRelation := @p195_l28

theorem p195_l30 [IsTopologicalGroup G] [FaithfulSMul G F] :
    IsGroupAtlas G (range (CocycleCore data F).localTriv) ∧
      Nonempty (StructuredBundle G F (CocycleCore data F).proj) := by
  let core := CocycleCore data F
  suffices atlas : IsGroupAtlas G (range core.localTriv) from ⟨atlas,⟨maximalBundle atlas⟩⟩
  refine ⟨inferInstance,inferInstance,inferInstance,fun base =>
    ⟨_,⟨core.indexAt base,rfl⟩,core.mem_baseSet_at base⟩,?_⟩
  rintro _ ⟨target,rfl⟩ _ ⟨source,rfl⟩
  refine ⟨data.change target source,data.continuous target source,fun base inside value => ?_⟩
  exact (core.coordChange_comp source (core.indexAt base) target base
    ⟨⟨inside.2,core.mem_baseSet_at base⟩,inside.1⟩ value).symm
abbrev RealizePrescribedTransitions := @p195_l30

end Laures.ABasicCourseInTopology.Chapter09
