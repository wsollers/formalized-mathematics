import Laures.ABasicCourseInTopology.Chapter09.BundleMaps

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Bundle Topology Chapter05
open scoped Classical

variable {X Y B D G H F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MulAction G X] [ContinuousSMul G X] {p : X → B}

section Associated
variable [MulAction G F] [ContinuousSMul G F] (bundle : Principal G p)

abbrev p199_l13 (G X F : Type*) [Group G] [MulAction G X] [MulAction G F] :=
  OrbitSpace G (X × F)
abbrev AssociatedSpace := p199_l13

def definition_9_2_6 (F : Type*) [TopologicalSpace F] [MulAction G F] :
    C(AssociatedSpace G X F,B) where
  toFun := Quotient.lift (fun pair => p pair.1) (by
    rintro _ point ⟨g,rfl⟩
    exact bundle.over g point.1)
  continuous_toFun := (p096_l26 G).continuous_iff.mpr (bundle.continuous.comp continuous_fst)
abbrev AssociatedProjection := @definition_9_2_6

def associatedChart (chart : Trivialization G p) (law : Adapted chart) :
    Trivialization F (AssociatedProjection bundle F) := by
  let projection := AssociatedProjection bundle F
  let region := projection ⁻¹' chart.baseSet
  let read : X × F → F := fun pair => (chart pair.1).2 • pair.2
  let label (orbit : AssociatedSpace G X F) := read orbit.out
  have readOrbit (pair : X × F) (inside : p pair.1 ∈ chart.baseSet) :
      label (project G pair) = read pair := by
    obtain ⟨g,rep⟩ := (Quotient.exact (Quotient.out_eq (project G pair)) :
      MulAction.orbitRel G (X × F) _ pair)
    unfold label
    rw [← rep]
    change (chart (g • pair.1)).2 • (g • pair.2) = _
    rw [law _ _ inside,mul_smul,inv_smul_smul]
  let origin (base : B) := chart.toOpenPartialHomeomorph.symm (base,1)
  have originAt (base) (inside : base ∈ chart.baseSet) : p (origin base) = base :=
    chart.proj_symm_apply' inside
  have labelContinuous : ContinuousOn label region := by
    rw [continuousOn_iff_continuous_restrict]
    apply ((p096_l26 G (X := X × F)).restrictPreimage_isOpen
      (chart.open_baseSet.preimage projection.continuous)).continuous_iff.mpr
    have localRead : ContinuousOn read (project G ⁻¹' region) :=
      (chart.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn
        fun _ inside => chart.mem_source.mpr inside).snd.smul continuous_snd.continuousOn
    exact (continuousOn_iff_continuous_restrict.mp localRead).congr fun pair =>
      (readOrbit pair.val pair.property).symm
  exact {
    baseSet := chart.baseSet
    open_baseSet := chart.open_baseSet
    source := region
    target := chart.baseSet ×ˢ univ
    source_eq := rfl
    target_eq := rfl
    toFun orbit := (projection orbit,label orbit)
    invFun pair := project G (origin pair.1,pair.2)
    proj_toFun _ _ := rfl
    open_source := chart.open_baseSet.preimage projection.continuous
    open_target := chart.open_baseSet.prod isOpen_univ
    map_source' := fun _ inside => ⟨inside,trivial⟩
    map_target' := fun pair inside => show p (origin pair.1) ∈ chart.baseSet from
      (originAt _ inside.1).symm ▸ inside.1
    left_inv' := by
      rintro ⟨⟨point,value⟩⟩ inside
      change project G (origin (p point),label (project G (point,value))) = project G (point,value)
      rw [readOrbit _ inside]
      refine Quotient.sound ⟨(chart point).2,Prod.ext ?_ rfl⟩
      change (chart point).2 • point = origin (p point)
      apply chartDeterminesPoint chart (by rw [bundle.over]; exact inside)
      · exact (bundle.over _ _).trans (originAt (p point) inside).symm
      · change (chart ((chart point).2 • point)).2 = (chart (origin (p point))).2
        rw [law _ _ inside,mul_inv_cancel]
        exact congrArg Prod.snd (chart.apply_symm_apply' inside).symm
    right_inv' := by
      rintro ⟨base,value⟩ ⟨inside,_⟩
      have labelOne : chart (origin base) = (base,1) := chart.apply_symm_apply' inside
      refine Prod.ext (originAt _ inside) ?_
      change label (project G (origin base,value)) = value
      rw [readOrbit _ (by dsimp; rwa [originAt _ inside])]
      simp [read,labelOne]
    continuousOn_toFun := projection.continuous.continuousOn.prodMk labelContinuous
    continuousOn_invFun := (p096_l26 G).continuous.comp_continuousOn
      ((chart.continuousOn_symm_prodMk_left.comp continuous_fst.continuousOn
        fun _ inside => inside.1).prodMk continuous_snd.continuousOn) }

theorem p199_l16 : LocallyTrivial F (AssociatedProjection bundle F) := by
  intro base
  obtain ⟨chart,inside,law⟩ := bundle.charts base
  exact ⟨associatedChart (F := F) bundle chart law,inside⟩
abbrev AssociatedLocalProducts := @p199_l16

theorem p199_l18 (left right : Trivialization G p) (leftLaw : Adapted left) (rightLaw : Adapted right)
    (base : B) (inLeft : base ∈ left.baseSet) (inRight : base ∈ right.baseSet) (value : F) :
    (associatedChart bundle right rightLaw).coordChange
      (associatedChart bundle left leftLaw) base value =
        right.coordChange left base 1 • value := by
  let origin := right.toOpenPartialHomeomorph.symm (base,1)
  let pair := (origin,value)
  obtain ⟨g,rep⟩ := (Quotient.exact (Quotient.out_eq (project G pair)) :
    MulAction.orbitRel G (X × F) _ pair)
  change (left (project G pair).out.1).2 • (project G pair).out.2 = (left origin).2 • value
  rw [← rep]
  change (left (g • origin)).2 • (g • value) = _
  rw [leftLaw _ _ (by unfold origin; rwa [right.proj_symm_apply' inRight]),mul_smul,inv_smul_smul]
abbrev AssociatedChangeOfCoordinates := @p199_l18

theorem structuredAssociated [FaithfulSMul G F] :
    Nonempty (StructuredBundle G F (AssociatedProjection bundle F)) := by
  choose chart inside adapted using bundle.charts
  let induced base := associatedChart (F := F) bundle (chart base) (adapted base)
  refine ⟨maximalBundle (charts := range induced) ⟨inferInstance,inferInstance,inferInstance,
    fun base => ⟨_,⟨base,rfl⟩,inside base⟩,?_⟩⟩
  rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩
  refine ⟨fun base => (chart right).coordChange (chart left) base 1,?_,fun base member value =>
    (p199_l18 bundle _ _ (adapted left) (adapted right) base member.1 member.2 value).symm⟩
  intro base member
  apply ContinuousAt.continuousWithinAt
  have inLeft : (chart right).toOpenPartialHomeomorph.symm (base,1) ∈ (chart left).source := by
    rw [(chart left).mem_source,(chart right).proj_symm_apply' member.2]; exact member.1
  exact (((chart left).toOpenPartialHomeomorph.continuousAt inLeft).comp_of_eq
    ((chart right).continuousAt_symm_prodMk_left (v := 1) member.2) rfl).snd

def definition_9_2_7 (projection : Y → B) :=
  {identify : AssociatedSpace G X F ≃ₜ Y //
    ∀ orbit, projection (identify orbit) = AssociatedProjection bundle F orbit}
abbrev AssociatedPresentation := @definition_9_2_7

def p200_l04 {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [MulAction G X']
    [ContinuousSMul G X'] {q : X' → D} (other : Principal G q)
    {projection : Y → B} {otherProjection : Y' → D}
    (left : AssociatedPresentation (F := F) bundle projection)
    (right : AssociatedPresentation (F := F) other otherProjection) :=
  {arrows : C(Y,Y') × PrincipalArrow G X X' // ∀ point value,
    arrows.1 (left.val (project G (point,value))) =
      right.val (project G (arrows.2.val point,value))}
abbrev AssociatedBundleMap := @p200_l04
end Associated

section Product
variable [MulAction H Y] [ContinuousSMul H Y] {q : Y → D}

def pairedAction (G H X Y : Type*) [Group G] [Group H] [MulAction G X] [MulAction H Y] :
    MulAction (G × H) (X × Y) where
  smul g point := (g.1 • point.1,g.2 • point.2)
  one_smul point := Prod.ext (one_smul G point.1) (one_smul H point.2)
  mul_smul g h point := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

def pairedChart (left : Trivialization G p) (right : Trivialization H q) :
    Trivialization (G × H) (Prod.map p q) where
  baseSet := left.baseSet ×ˢ right.baseSet
  open_baseSet := left.open_baseSet.prod right.open_baseSet
  source := left.source ×ˢ right.source
  target := (left.baseSet ×ˢ right.baseSet) ×ˢ univ
  source_eq := by ext point; exact and_congr left.mem_source right.mem_source
  target_eq := rfl
  open_source := left.open_source.prod right.open_source
  open_target := (left.open_baseSet.prod right.open_baseSet).prod isOpen_univ
  toFun point := ((p point.1,q point.2),( (left point.1).2,(right point.2).2))
  invFun pair := (left.toOpenPartialHomeomorph.symm (pair.1.1,pair.2.1),
    right.toOpenPartialHomeomorph.symm (pair.1.2,pair.2.2))
  proj_toFun _ _ := rfl
  map_source' _ inside := ⟨⟨left.mem_source.mp inside.1,right.mem_source.mp inside.2⟩,trivial⟩
  map_target' _ inside := ⟨left.map_target (left.mem_target.mpr inside.1.1),
    right.map_target (right.mem_target.mpr inside.1.2)⟩
  left_inv' _ inside := Prod.ext (left.symm_apply_mk_proj inside.1) (right.symm_apply_mk_proj inside.2)
  right_inv' pair inside := by
    have leftLabel := congrArg Prod.snd (left.apply_symm_apply' (x := pair.2.1) inside.1.1)
    have rightLabel := congrArg Prod.snd (right.apply_symm_apply' (x := pair.2.2) inside.1.2)
    apply Prod.ext
    · exact Prod.ext (left.proj_symm_apply' (x := pair.2.1) inside.1.1)
        (right.proj_symm_apply' (x := pair.2.2) inside.1.2)
    · exact Prod.ext leftLabel rightLabel
  continuousOn_toFun := ((left.continuousOn_proj.comp continuous_fst.continuousOn
    fun _ inside => inside.1).prodMk (right.continuousOn_proj.comp continuous_snd.continuousOn
      fun _ inside => inside.2)).prodMk
    ((left.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn
      fun _ inside => inside.1).snd.prodMk
        (right.toOpenPartialHomeomorph.continuousOn.comp continuous_snd.continuousOn
          fun _ inside => inside.2).snd)
  continuousOn_invFun := (left.toOpenPartialHomeomorph.continuousOn_symm.comp
    (continuous_fst.fst.prodMk continuous_snd.fst).continuousOn
    fun _ inside => left.mem_target.mpr inside.1.1).prodMk
      (right.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
        fun _ inside => right.mem_target.mpr inside.1.2)

theorem exercise_9_2_156 (first : Principal G p) (second : Principal H q) :
    letI := pairedAction G H X Y
    ContinuousSMul (G × H) (X × Y) ∧ Principal (G × H) (Prod.map p q) := by
  letI := pairedAction G H X Y
  refine ⟨⟨(continuous_fst.fst.smul continuous_snd.fst).prodMk
    (continuous_fst.snd.smul continuous_snd.snd)⟩,
    fun g point => Prod.ext (first.over g.1 point.1) (second.over g.2 point.2),?_⟩
  intro base
  obtain ⟨left,insideLeft,lawLeft⟩ := first.charts base.1
  obtain ⟨right,insideRight,lawRight⟩ := second.charts base.2
  exact ⟨pairedChart left right,⟨insideLeft,insideRight⟩,fun g point inside =>
    Prod.ext (lawLeft g.1 point.1 inside.1) (lawRight g.2 point.2 inside.2)⟩
abbrev ProductOfPrincipalBundles := @exercise_9_2_156

end Product
end Laures.ABasicCourseInTopology.Chapter09
