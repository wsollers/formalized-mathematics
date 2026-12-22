import Laures.ABasicCourseInTopology.Chapter09.BaseChange

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Bundle Topology Chapter05 Chapter02

variable {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

abbrev p196_l23 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  Chapter05.example_5_1_6_regular (G := G)
abbrev RegularGroupAction := p196_l23

abbrev definition_9_2_1 (G : Type*) [Group G] [TopologicalSpace G] (p : X → B) :=
  StructuredBundle G G p
abbrev PrincipalBundle := @definition_9_2_1

theorem p197_l05 : Chapter05.definition_5_1_4_left
    (fun (g : G) (pair : B × G) => (pair.1,pair.2 * g⁻¹)) :=
  ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul continuous_fst.inv),
    by simp,fun g h pair => by simp [mul_assoc]⟩
abbrev InverseRightTranslations := @p197_l05

theorem p197_l07 (transition coordinate g : G) :
    transition * (coordinate * g⁻¹) = (transition * coordinate) * g⁻¹ :=
  (mul_assoc _ _ _).symm
abbrev TranslationsCommute := @p197_l07

def slide (chart : Trivialization G p) (g : G) (point : X) :=
  chart.toOpenPartialHomeomorph.symm (p point,(chart point).2 * g⁻¹)

lemma slideOver (chart : Trivialization G p) (g : G) (point : X)
    (inside : p point ∈ chart.baseSet) : p (slide chart g point) = p point :=
  chart.proj_symm_apply' inside

lemma slideRead (chart : Trivialization G p) (g : G) (point : X)
    (inside : p point ∈ chart.baseSet) :
    (chart (slide chart g point)).2 = (chart point).2 * g⁻¹ :=
  congrArg Prod.snd (chart.apply_symm_apply' inside)

lemma chartDeterminesPoint (chart : Trivialization G p) {x y : X}
    (inside : p x ∈ chart.baseSet) (sameBase : p x = p y)
    (sameLabel : (chart x).2 = (chart y).2) : x = y := by
  have otherInside : p y ∈ chart.baseSet := sameBase ▸ inside
  apply chart.toOpenPartialHomeomorph.injOn (chart.mem_source.mpr inside) (chart.mem_source.mpr otherInside)
  exact Prod.ext ((chart.coe_fst' inside).trans (sameBase.trans (chart.coe_fst' otherInside).symm)) sameLabel

lemma slideAgrees {left right : Trivialization G p} (compatible : Compatible G left right)
    (g : G) (point : X) (inLeft : p point ∈ left.baseSet) (inRight : p point ∈ right.baseSet) :
    slide left g point = slide right g point := by
  obtain ⟨change,_,equation⟩ := compatible
  have transition := equation (p point) ⟨inLeft,inRight⟩
  apply chartDeterminesPoint left (by rwa [slideOver left g point inLeft])
    ((slideOver left g point inLeft).trans (slideOver right g point inRight).symm)
  rw [slideRead left g point inLeft]
  change (left point).2 * g⁻¹ = right.coordChange left (p point) ((right point).2 * g⁻¹)
  rw [← transition,← right.coordChange_apply_snd left inRight,← transition]
  exact mul_assoc _ _ _

def preferred (bundle : PrincipalBundle G p) (base : B) :=
  (bundle.property.1.2.2.2.1 base).choose

lemma preferredSpec (bundle : PrincipalBundle G p) (base : B) :
    preferred bundle base ∈ bundle.val ∧ base ∈ (preferred bundle base).baseSet :=
  (bundle.property.1.2.2.2.1 base).choose_spec

def move (bundle : PrincipalBundle G p) (g : G) (point : X) :=
  slide (preferred bundle (p point)) g point

theorem p197_l11 (bundle : PrincipalBundle G p) (chart : Trivialization G p)
    (member : chart ∈ bundle.val) (g : G) (point : X) (inside : p point ∈ chart.baseSet) :
    move bundle g point = slide chart g point :=
  slideAgrees (bundle.property.1.2.2.2.2 _ (preferredSpec bundle _).1 _ member)
    g point (preferredSpec bundle _).2 inside
abbrev ActionInEveryChart := @p197_l11

lemma moveOver (bundle : PrincipalBundle G p) (g : G) (point : X) :
    p (move bundle g point) = p point := slideOver _ _ _ (preferredSpec bundle _).2

def bundleAction (bundle : PrincipalBundle G p) : MulAction G X where
  smul := move bundle
  one_smul point := by
    let chart := preferred bundle (p point)
    have inside := (preferredSpec bundle (p point)).2
    change slide chart 1 point = point
    unfold slide
    rw [inv_one,mul_one,chart.symm_apply_mk_proj (chart.mem_source.mpr inside)]
  mul_smul g h point := by
    let chart := preferred bundle (p point)
    have member := (preferredSpec bundle (p point)).1
    have inside := (preferredSpec bundle (p point)).2
    have translated : p (move bundle h point) ∈ chart.baseSet := by
      rw [moveOver bundle h point]
      exact inside
    change move bundle (g*h) point = move bundle g (move bundle h point)
    rw [p197_l11 bundle chart member g _ translated]
    change slide chart (g*h) point = _
    unfold slide
    rw [moveOver bundle h point,
      show (chart (move bundle h point)).2 = (chart point).2 * h⁻¹ from slideRead chart h point inside,
      mul_inv_rev,mul_assoc]

theorem p197_l12 (bundle : PrincipalBundle G p) :
    letI := bundleAction bundle
    ContinuousSMul G X := by
  letI := bundleAction bundle
  constructor
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,point⟩
  let chart := preferred bundle (p point)
  have inside := (preferredSpec bundle (p point)).2
  have inSource : point ∈ chart.source := chart.mem_source.mpr inside
  have openSource := chart.open_source.mem_nhds inSource
  have chartAt : ContinuousAt (fun pair : G × X => chart pair.2) (g,point) :=
    (chart.toOpenPartialHomeomorph.continuousAt inSource).comp_of_eq continuous_snd.continuousAt rfl
  have coordinates : ContinuousAt (fun pair : G × X => (p pair.2,(chart pair.2).2 * pair.1⁻¹)) (g,point) :=
    ((locallyTrivialContinuous (p195_l06 bundle)).comp continuous_snd).continuousAt.prodMk
      (chartAt.snd.mul continuous_fst.continuousAt.inv)
  have inTarget : (p point,(chart point).2 * g⁻¹) ∈ chart.target := chart.mem_target.mpr inside
  refine ((chart.toOpenPartialHomeomorph.continuousAt_symm
    inTarget).comp_of_eq coordinates rfl).congr ?_
  filter_upwards [(continuous_snd.continuousAt (x := (g,point))).preimage_mem_nhds openSource]
    with pair inChart
  exact (p197_l11 bundle chart (preferredSpec bundle _).1 pair.1 pair.2 (chart.mem_source.mp inChart)).symm
abbrev ContinuousPrincipalAction := @p197_l12

section WithAction
variable [MulAction G X]

def Adapted (chart : Trivialization G p) :=
  ∀ (g : G) point, p point ∈ chart.baseSet → (chart (g • point)).2 = (chart point).2 * g⁻¹

structure Principal (G : Type*) [Group G] [TopologicalSpace G] [MulAction G X] (p : X → B) : Prop where
  over : ∀ (g : G) point, p (g • point) = p point
  charts : ∀ base, ∃ chart : Trivialization G p, base ∈ chart.baseSet ∧ Adapted chart

lemma Principal.localProducts (bundle : Principal G p) : LocallyTrivial G p :=
  fun base => (bundle.charts base).imp fun _ inside => inside.1

lemma Principal.continuous (bundle : Principal G p) : Continuous p :=
  locallyTrivialContinuous bundle.localProducts

lemma Principal.surjective (bundle : Principal G p) : Function.Surjective p := by
  intro base
  obtain ⟨chart,inside,_⟩ := bundle.charts base
  exact ⟨chart.toOpenPartialHomeomorph.symm (base,1),chart.proj_symm_apply' inside⟩

lemma Principal.quotient (bundle : Principal G p) : IsQuotientMap p := by
  have openMap : IsOpenMap p := isOpenMap_iff_nhds_le.mpr fun point => by
    obtain ⟨chart,inside,_⟩ := bundle.charts (p point)
    exact (chart.map_proj_nhds (chart.mem_source.mpr inside)).ge
  exact openMap.isQuotientMap bundle.continuous bundle.surjective

lemma adaptedTransition (bundle : Principal G p) {source target : Trivialization G p}
    (sourceLaw : Adapted source) (targetLaw : Adapted target) {base : B}
    (inSource : base ∈ source.baseSet) (inTarget : base ∈ target.baseSet) (value : G) :
    source.coordChange target base 1 * value = source.coordChange target base value := by
  let origin := source.toOpenPartialHomeomorph.symm (base,1)
  have projects : p origin = base := source.proj_symm_apply' inSource
  have samePoint : value⁻¹ • origin = source.toOpenPartialHomeomorph.symm (base,value) := by
    apply chartDeterminesPoint source (by rw [bundle.over,projects]; exact inSource)
    · rw [bundle.over,projects,source.proj_symm_apply' inSource]
    · rw [sourceLaw _ _ (by rwa [projects]),source.apply_symm_apply' (x := value) inSource]
      have label : source origin = (base,1) := source.apply_symm_apply' inSource
      rw [label,inv_inv,one_mul]
  have equation := targetLaw value⁻¹ origin (by rwa [projects])
  rw [samePoint,inv_inv] at equation
  exact equation.symm

def Principal.asBundle [ContinuousSMul G X] (bundle : Principal G p) : PrincipalBundle G p := by
  let family := {chart : Trivialization G p | Adapted chart}
  refine maximalBundle (charts := family) ⟨inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro base
    obtain ⟨chart,inside,law⟩ := bundle.charts base
    exact ⟨chart,law,inside⟩
  intro target targetLaw source sourceLaw
  refine ⟨fun base => source.coordChange target base 1,?_,
    fun _ inside => adaptedTransition bundle sourceLaw targetLaw inside.2 inside.1⟩
  intro base inside
  apply ContinuousAt.continuousWithinAt
  have pointInTarget : source.toOpenPartialHomeomorph.symm (base,1) ∈ target.source := by
    rw [target.mem_source,source.proj_symm_apply' inside.2]; exact inside.1
  exact ((target.toOpenPartialHomeomorph.continuousAt pointInTarget).comp_of_eq
    (source.continuousAt_symm_prodMk_left (v := 1) inside.2) rfl).snd

theorem theorem_9_2_2_free (bundle : Principal G p) : Free G X := by
  intro point
  obtain ⟨chart,inside,law⟩ := bundle.charts (p point)
  apply eq_bot_iff.mpr
  intro g stabilizes
  have equation := law g point inside
  rw [MulAction.mem_stabilizer_iff.mp stabilizes] at equation
  exact Subgroup.mem_bot.mpr (inv_eq_one.mp (mul_left_cancel (equation.symm.trans (mul_one _).symm)))
abbrev PrincipalActionFree := @theorem_9_2_2_free

theorem p197_l21 (bundle : Principal G p) (base : B) :
    ∃ identify : Chapter08.Fiber p base ≃ₜ G,
      ∀ (g : G) (point : Chapter08.Fiber p base),
        identify ⟨g • point.val,(bundle.over g _).trans point.property⟩ = identify point * g⁻¹ := by
  obtain ⟨chart,inside,law⟩ := bundle.charts base
  have member (point : Chapter08.Fiber p base) : point.val ∈ chart.source :=
    chart.mem_source.mpr (point.property.symm ▸ inside)
  refine ⟨{
    toFun point := (chart point.val).2
    invFun label := ⟨chart.toOpenPartialHomeomorph.symm (base,label),chart.proj_symm_apply' inside⟩
    left_inv point := Subtype.ext (by
      change chart.toOpenPartialHomeomorph.symm (base,(chart point.val).2) = point.val
      exact (congrArg (fun b => chart.toOpenPartialHomeomorph.symm (b,(chart point.val).2))
        (show p point.val = base from point.property).symm).trans
          (chart.symm_apply_mk_proj (member point)))
    right_inv label := congrArg Prod.snd (chart.apply_symm_apply' inside)
    continuous_toFun := (chart.toOpenPartialHomeomorph.continuousOn.comp_continuous
      continuous_subtype_val member).snd
    continuous_invFun := (chart.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => chart.mem_target.mpr inside)).subtype_mk _ },
    fun g point => law g point.val (chart.mem_source.mp (member point))⟩
abbrev EquivariantPrincipalFiber := @p197_l21

lemma Principal.transitive (bundle : Principal G p) {x y : X} (same : p x = p y) :
    ∃ g : G, g • x = y := by
  obtain ⟨chart,inside,law⟩ := bundle.charts (p x)
  refine ⟨(chart y).2⁻¹ * (chart x).2,chartDeterminesPoint chart (by rwa [bundle.over])
    ((bundle.over _ _).trans same) ?_⟩
  rw [law _ _ inside,mul_inv_rev,inv_inv,mul_inv_cancel_left]

theorem theorem_9_2_2 (bundle : Principal G p) :
    ∃ identify : OrbitSpace G X ≃ₜ B, ∀ point, identify (project G point) = p point := by
  apply equalFiberHomeomorph (p096_l26 G) bundle.quotient
  intro left right
  rw [Quotient.eq]
  exact ⟨fun ⟨g,equation⟩ => equation ▸ bundle.over g right,
    fun same => bundle.transitive same.symm⟩
abbrev PrincipalOrbitSpace := @theorem_9_2_2

end WithAction

lemma principalOfAtlas (bundle : PrincipalBundle G p) :
    letI := bundleAction bundle
    Principal G p := by
  letI := bundleAction bundle
  refine ⟨moveOver bundle,fun base => ⟨preferred bundle base,(preferredSpec bundle base).2,?_⟩⟩
  intro g point inside
  change (preferred bundle base (move bundle g point)).2 = _
  rw [p197_l11 bundle _ (preferredSpec bundle base).1 g point inside]
  exact slideRead _ _ _ inside

end Laures.ABasicCourseInTopology.Chapter09
