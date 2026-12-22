import Laures.ABasicCourseInTopology.Chapter09.Charts

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Bundle Set Filter Topology

variable {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : X → B} (G : Type*) [Group G] [TopologicalSpace G] [MulAction G F]

abbrev definition_9_1_7_effective (G F : Type*) [Group G] [MulAction G F] := FaithfulSMul G F
abbrev EffectiveAction := definition_9_1_7_effective

def Represents (target source : Trivialization F p) (base : B) (coefficient : G) :=
  ∀ value : F, coefficient • value = source.coordChange target base value

-- Values off the overlap do not affect either the equation or continuity.
def Compatible (target source : Trivialization F p) : Prop :=
  ∃ change : B → G, ContinuousOn change (target.baseSet ∩ source.baseSet) ∧
    ∀ base ∈ target.baseSet ∩ source.baseSet, Represents G target source base (change base)

def definition_9_1_7 (charts : Set (Trivialization F p)) :=
  IsTopologicalGroup G ∧ ContinuousSMul G F ∧ FaithfulSMul G F ∧ IsAtlas charts ∧
    ∀ target ∈ charts, ∀ source ∈ charts, Compatible G target source
abbrev IsGroupAtlas := @definition_9_1_7

variable {G} {source middle target : Trivialization F p} {base : B}
  {charts other : Set (Trivialization F p)}

theorem p194_l23 [FaithfulSMul G F] {first second : G}
    (oneChange : Represents G target source base first)
    (anotherChange : Represents G target source base second) : first = second :=
  eq_of_smul_eq_smul fun value : F => (oneChange value).trans (anotherChange value).symm
abbrev UniqueTransitionCoefficient := @p194_l23

theorem Represents.compose {left right : G} (leftChange : Represents G target middle base left)
    (rightChange : Represents G middle source base right) (inSource : base ∈ source.baseSet)
    (inMiddle : base ∈ middle.baseSet) : Represents G target source base (left * right) := by
  intro value
  rw [mul_smul,rightChange value,leftChange,source.coordChange_coordChange middle target inSource inMiddle]

theorem exercise_9_1_149_identity [FaithfulSMul G F] {diagonal : G}
    (inside : base ∈ target.baseSet) (sameChart : Represents G target target base diagonal) :
    diagonal = 1 :=
  p194_l23 sameChart fun value => (one_smul G value).trans (target.coordChange_same_apply inside value).symm
abbrev DiagonalTransition := @exercise_9_1_149_identity

theorem exercise_9_1_149_inverse [FaithfulSMul G F] {forward backward : G}
    (inSource : base ∈ source.baseSet) (inTarget : base ∈ target.baseSet)
    (outward : Represents G target source base forward)
    (returning : Represents G source target base backward) : backward = forward⁻¹ :=
  eq_inv_of_mul_eq_one_left (exercise_9_1_149_identity inSource (returning.compose outward inSource inTarget))
abbrev ReverseTransition := @exercise_9_1_149_inverse

theorem exercise_9_1_149 [FaithfulSMul G F] {first second third : G}
    (inTarget : base ∈ target.baseSet) (inMiddle : base ∈ middle.baseSet)
    (inSource : base ∈ source.baseSet)
    (firstChange : Represents G target middle base first)
    (secondChange : Represents G middle source base second)
    (thirdChange : Represents G source target base third) : first * second * third = 1 :=
  exercise_9_1_149_identity inTarget
    ((firstChange.compose secondChange inSource inMiddle).compose thirdChange inTarget inSource)
abbrev TripleTransitionIdentity := @exercise_9_1_149

theorem exercise_9_1_150 (atlas : IsGroupAtlas G charts)
    (wholeChart : Trivialization F p) (member : wholeChart ∈ charts) (full : wholeChart.baseSet = univ) :
    ∃ gauges : ↥charts → B → G, (∀ chart, ContinuousOn (gauges chart) chart.val.baseSet) ∧
      ∀ left right : ↥charts, ∀ point ∈ left.val.baseSet ∩ right.val.baseSet,
        ∀ coefficient, Represents G left.val right.val point coefficient →
          coefficient = gauges left point * (gauges right point)⁻¹ := by
  letI := atlas.2.2.1
  choose gauges continuousGauge represents using
    fun chart : ↥charts => atlas.2.2.2.2 chart.val chart.property wholeChart member
  refine ⟨gauges,fun chart => by simpa [full] using continuousGauge chart,?_⟩
  intro left right point inside coefficient change
  have inGlobal : point ∈ wholeChart.baseSet := by rw [full]; trivial
  apply eq_mul_inv_of_mul_eq
  exact p194_l23 (change.compose (represents right point ⟨inside.2,inGlobal⟩) inGlobal inside.2)
    (represents left point ⟨inside.1,inGlobal⟩)
abbrev TrivialTransitionCoboundary := @exercise_9_1_150

def p194_l26 (G : Type*) [Group G] [TopologicalSpace G] [MulAction G F]
    (left right : Set (Trivialization F p)) := IsGroupAtlas G (left ∪ right)
abbrev AtlasAgreement := @p194_l26

def completion (G : Type*) [Group G] [TopologicalSpace G] [MulAction G F]
    (charts : Set (Trivialization F p)) : Set (Trivialization F p) :=
  {chart | ∀ original ∈ charts, Compatible G chart original ∧ Compatible G original chart}

lemma compatibleThroughAtlas (atlas : IsGroupAtlas G charts)
    (targetMember : target ∈ completion G charts)
    (sourceMember : source ∈ completion G charts) : Compatible G target source := by
  classical
  letI := atlas.1
  letI := atlas.2.2.1
  choose bridge inAtlas inBridge using atlas.2.2.2.1
  choose left continuousLeft representsLeft using
    fun point => (targetMember (bridge point) (inAtlas point)).1
  choose right continuousRight representsRight using
    fun point => (sourceMember (bridge point) (inAtlas point)).2
  let product (center point : B) := left center point * right center point
  have realizes (center point : B) (inside : point ∈ target.baseSet ∩ source.baseSet)
      (inPatch : point ∈ (bridge center).baseSet) :
      Represents G target source point (product center point) :=
    (representsLeft center point ⟨inside.1,inPatch⟩).compose
      (representsRight center point ⟨inPatch,inside.2⟩) inside.2 inPatch
  refine ⟨fun point => product point point,?_,fun point inside => realizes point point inside (inBridge point)⟩
  intro center inside
  have localLeft := (continuousLeft center).continuousAt
    ((target.open_baseSet.inter (bridge center).open_baseSet).mem_nhds ⟨inside.1,inBridge center⟩)
  have localRight := (continuousRight center).continuousAt
    (((bridge center).open_baseSet.inter source.open_baseSet).mem_nhds ⟨inBridge center,inside.2⟩)
  apply ContinuousAt.continuousWithinAt
  refine (localLeft.mul localRight).congr ?_
  filter_upwards [(target.open_baseSet.inter source.open_baseSet).mem_nhds inside,
    (bridge center).open_baseSet.mem_nhds (inBridge center)] with point inOverlap inPatch
  exact p194_l23 (realizes center point inOverlap inPatch) (realizes point point inOverlap (inBridge point))

theorem p194_l27 (atlas : IsGroupAtlas G charts) :
    charts ⊆ completion G charts ∧ IsGroupAtlas G (completion G charts) ∧
      ∀ family, AtlasAgreement G charts family → family ⊆ completion G charts := by
  have extendsAtlas : charts ⊆ completion G charts := fun _ member _ original =>
    ⟨atlas.2.2.2.2 _ member _ original,atlas.2.2.2.2 _ original _ member⟩
  refine ⟨extendsAtlas,⟨atlas.1,atlas.2.1,atlas.2.2.1,?_,
    fun _ left _ right => compatibleThroughAtlas atlas left right⟩,?_⟩
  · intro point
    obtain ⟨chart,member,inside⟩ := atlas.2.2.2.1 point
    exact ⟨chart,extendsAtlas member,inside⟩
  · intro family agrees chart member original inOriginal
    exact ⟨agrees.2.2.2.2 _ (.inr member) _ (.inl inOriginal),
      agrees.2.2.2.2 _ (.inl inOriginal) _ (.inr member)⟩
abbrev LargestCompatibleAtlas := @p194_l27

def definition_9_1_8 (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] (p : X → B) :=
  {charts : Set (Trivialization F p) // IsGroupAtlas G charts ∧
    ∀ larger, IsGroupAtlas G larger → charts ⊆ larger → larger ⊆ charts}
abbrev StructuredBundle := @definition_9_1_8

def maximalBundle (atlas : IsGroupAtlas G charts) : StructuredBundle G F p := by
  obtain ⟨extendsAtlas,completeAtlas,largest⟩ := p194_l27 atlas
  refine ⟨completion G charts,completeAtlas,fun larger largerAtlas extension => largest larger ?_⟩
  unfold AtlasAgreement p194_l26
  rwa [union_eq_self_of_subset_left (extendsAtlas.trans extension)]

theorem p195_l06 (bundle : StructuredBundle G F p) : LocallyTrivial F p :=
  p192_l37.mpr ⟨bundle.val,bundle.property.1.2.2.2.1⟩
abbrev ForgetStructureGroup := @p195_l06

local instance atlasSymmetryTopology : TopologicalSpace (F ≃ₜ F) :=
  TopologicalSpace.induced Chapter05.forgetHomeo inferInstance

local instance evaluationAction : MulAction (F ≃ₜ F) F where
  smul symmetry value := symmetry value
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem p195_l07 [IsTopologicalGroup (F ≃ₜ F)] [ContinuousSMul (F ≃ₜ F) F]
    (localProducts : LocallyTrivial F p) : Nonempty (StructuredBundle (F ≃ₜ F) F p) := by
  classical
  obtain ⟨family,cover⟩ := p192_l37.mp localProducts
  refine ⟨maximalBundle (charts := family) ⟨inferInstance,inferInstance,
    ⟨fun equality => Homeomorph.ext equality⟩,cover,?_⟩⟩
  intro target _ source _
  let transition := TransitionFunction target source
  refine ⟨fun point => if inside : point ∈ target.baseSet ∩ source.baseSet then
    transition ⟨point,inside⟩ else 1,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · exact transition.continuous.congr fun point => by simp [Set.restrict,point.property]
  · intro point inside value
    simp only [dif_pos inside] <;> rfl
abbrev FullSymmetryBundle := @p195_l07

theorem p195_l10 [CompactSpace F] [T2Space F] (localProducts : LocallyTrivial F p) :
    Nonempty (StructuredBundle (F ≃ₜ F) F p) := by
  letI := (Chapter05.theorem_5_1_8 F).1
  letI : ContinuousSMul (F ≃ₜ F) F := ⟨(Chapter05.theorem_5_1_8 F).2.1⟩
  exact p195_l07 localProducts
abbrev CompactHausdorffStructureGroup := @p195_l10

end Laures.ABasicCourseInTopology.Chapter09
