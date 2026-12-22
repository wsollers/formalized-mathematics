import Laures.ABasicCourseInTopology.Chapter09.Atlases
import Laures.ABasicCourseInTopology.Chapter05.Proper

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Topology Bundle Chapter02 Chapter05
open scoped Classical

variable {X B T F G : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace F] [Group G] [TopologicalSpace G]

theorem exercise_9_1_152 [MulAction G X] [ContinuousSMul G X] [DiscreteTopology G]
    [ProperSMul G X] (freeAction : Free G X) :
    let projection : C(X,OrbitSpace G X) := ⟨project G,(p096_l26 G).continuous⟩
    TrivialProjection G (BaseChange projection projection) := by
  let transportChart := ((theorem_5_3_5_ab G X freeAction).mp inferInstance).2.homeomorph _
  let pairs := Homeomorph.setCongr (p104_l26 G X).2
  let fromProduct := ((Homeomorph.prodComm X G).trans transportChart).trans pairs
  refine ⟨fromProduct.symm,?_⟩
  intro pair
  obtain ⟨coordinates,rfl⟩ := fromProduct.surjective pair
  exact congrArg Prod.fst (fromProduct.symm_apply_apply coordinates)
abbrev SelfPullbackOfOrbitProjection := @exercise_9_1_152

variable (projection : C(X,B)) (along : C(T,B))

def pullChart (chart : Trivialization F projection) (center : T)
    (inside : along center ∈ chart.baseSet) :
    Trivialization F (BaseChange projection along) := by
  let region := along ⁻¹' chart.baseSet
  let decode : T × F → FiberProduct along projection := fun pair =>
    let parameter := if pair.1 ∈ region then pair.1 else center
    ⟨(parameter,chart.toOpenPartialHomeomorph.symm (along parameter,pair.2)),
      (chart.proj_symm_apply' (by
        dsimp [parameter]; split
        · assumption
        · exact inside)).symm⟩
  have decodeAt (parameter : T) (value : F) (member : parameter ∈ region) :
      (decode (parameter,value)).val =
        (parameter,chart.toOpenPartialHomeomorph.symm (along parameter,value)) := by
    simp [decode,member]
  have inSource (point : FiberProduct along projection) (member : point.val.1 ∈ region) :
      point.val.2 ∈ chart.source := by
    rw [chart.mem_source,← point.property]; exact member
  exact {
    baseSet := region
    open_baseSet := chart.open_baseSet.preimage along.continuous
    toFun := fun point => (point.val.1,(chart point.val.2).2)
    invFun := decode
    source := (BaseChange projection along) ⁻¹' region
    target := region ×ˢ univ
    map_source' := fun _ member => ⟨member,trivial⟩
    map_target' := by
      rintro ⟨parameter,value⟩ ⟨member,_⟩
      change (decode (parameter,value)).val.1 ∈ region
      rw [decodeAt parameter value member]; exact member
    left_inv' := by
      intro point member
      apply Subtype.ext
      change point.val.1 ∈ region at member
      rw [decodeAt point.val.1 _ member,point.property,chart.symm_apply_mk_proj (inSource point member)]
    right_inv' := by
      rintro ⟨parameter,value⟩ ⟨member,_⟩
      rw [decodeAt parameter value member,chart.apply_symm_apply' (b := along parameter) member]
    open_source := (chart.open_baseSet.preimage along.continuous).preimage (BaseChange projection along).continuous
    open_target := (chart.open_baseSet.preimage along.continuous).prod isOpen_univ
    continuousOn_toFun := continuous_subtype_val.fst.continuousOn.prodMk
      (chart.toOpenPartialHomeomorph.continuousOn.comp continuous_subtype_val.snd.continuousOn inSource).snd
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      refine (continuous_fst.continuousOn.prodMk (chart.toOpenPartialHomeomorph.continuousOn_symm.comp
        (along.continuous.prodMap continuous_id).continuousOn
        (fun _ member => chart.mem_target.mpr member.1))).congr ?_
      exact fun pair member => decodeAt pair.1 pair.2 member.1
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

theorem exercise_9_1_153 [MulAction G F] (bundle : StructuredBundle G F projection) :
    Nonempty (StructuredBundle G F (BaseChange projection along)) := by
  have atlas := bundle.property.1
  choose chart member covers using fun parameter => atlas.2.2.2.1 (along parameter)
  let pulled parameter := pullChart projection along (chart parameter) parameter (covers parameter)
  refine ⟨maximalBundle (charts := range pulled) ⟨atlas.1,atlas.2.1,atlas.2.2.1,
    fun parameter => ⟨_,⟨parameter,rfl⟩,covers parameter⟩,?_⟩⟩
  rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩
  obtain ⟨change,continuousChange,represents⟩ :=
    atlas.2.2.2.2 _ (member left) _ (member right)
  refine ⟨change ∘ along,continuousChange.comp along.continuous.continuousOn
    (fun _ inside => inside),fun parameter inside value => ?_⟩
  have inRight : along parameter ∈ (chart right).baseSet := inside.2
  change change (along parameter) • value = _
  rw [represents (along parameter) inside value]
  simp [Trivialization.coordChange,pulled,pullChart,inRight]
abbrev PullbackWithStructureGroup := @exercise_9_1_153

end Laures.ABasicCourseInTopology.Chapter09
