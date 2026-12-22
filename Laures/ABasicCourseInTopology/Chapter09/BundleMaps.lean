import Laures.ABasicCourseInTopology.Chapter09.Principal

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter05 Chapter02 Set Bundle Topology
open scoped Classical

variable {G X Y B D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace D]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  {p : X → B} {q : Y → B}

abbrev definition_9_2_4 (G : Type*) [Group G] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :=
  GMaps G X Y
abbrev PrincipalArrow := definition_9_2_4

def definition_9_2_4_over (p : X → B) (q : Y → B) (arrow : PrincipalArrow G X Y) :=
  ∀ point, q (arrow.val point) = p point
abbrev OverIdentity := @definition_9_2_4_over

structure PrincipalObject.{g,t,b} (G : Type g) [Group G] [TopologicalSpace G] where
  total : GSpace.{g,t} G
  base : Type b
  [topology : TopologicalSpace base]
  projection : total.carrier → base
  principal : Principal G projection

def p198_l25 (G : Type*) [Group G] [TopologicalSpace G] :
    CategoryTheory.Category (PrincipalObject G) where
  Hom source target := PrincipalArrow G source.total.carrier target.total.carrier
  id _ := idG G
  comp := afterG G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
abbrev PrincipalBundleCategory := p198_l25

theorem p198_l28 (arrow : C(B × G,B × G)) (over : ∀ pair, (arrow pair).1 = pair.1)
    (equivariant : ∀ base value g, (arrow (base,value*g⁻¹)).2 = (arrow (base,value)).2 * g⁻¹) :
    ∃ coefficient : C(B,G), (∀ base value, arrow (base,value) = (base,coefficient base * value)) ∧
      Function.LeftInverse (fun pair : B × G => (pair.1,(coefficient pair.1)⁻¹ * pair.2)) arrow ∧
      Function.RightInverse (fun pair : B × G => (pair.1,(coefficient pair.1)⁻¹ * pair.2)) arrow := by
  let coefficient : C(B,G) := ⟨fun base => (arrow (base,1)).2,
    (arrow.continuous.comp (continuous_id.prodMk continuous_const)).snd⟩
  have formula (base value) : arrow (base,value) = (base,coefficient base * value) :=
    Prod.ext (over _) (by simpa [coefficient] using equivariant base 1 value⁻¹)
  refine ⟨coefficient,formula,?_,?_⟩
  · rintro ⟨base,value⟩
    simp [formula]
  · rintro ⟨base,value⟩
    simp [formula]
abbrev GaugeAndInverse := @p198_l28

namespace Principal
variable (bundle : Principal G p)

def division (x y : X) : G := if same : p x = p y then (bundle.transitive same).choose else 1

lemma divide {x y : X} (same : p x = p y) : bundle.division x y • x = y := by
  unfold division
  rw [dif_pos same]
  exact (bundle.transitive same).choose_spec

include bundle in
lemma cancel {x : X} {g h : G} (equal : g • x = h • x) : g = h :=
  (p096_l22 G (theorem_9_2_2_free bundle) x).2.1 (mem_univ _) (mem_univ _) equal

lemma divisionInChart {chart : Trivialization G p} (law : Adapted chart)
    {x y : X} (same : p x = p y) (inside : p x ∈ chart.baseSet) :
    bundle.division x y = (chart y).2⁻¹ * (chart x).2 := by
  have equation := law (bundle.division x y) x inside
  rw [bundle.divide same] at equation
  calc
    _ = ((chart x).2 * (bundle.division x y)⁻¹)⁻¹ * (chart x).2 := by
      rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    _ = _ := by rw [← equation]

lemma divisionContinuousAt {first second : D → X} {center : D}
    (firstContinuous : ContinuousAt first center) (secondContinuous : ContinuousAt second center)
    (same : ∀ᶠ point in 𝓝 center, p (first point) = p (second point)) :
    ContinuousAt (fun point => bundle.division (first point) (second point)) center := by
  obtain ⟨chart,inside,law⟩ := bundle.charts (p (first center))
  have inFirst : first center ∈ chart.source := chart.mem_source.mpr inside
  have inSecond : second center ∈ chart.source :=
    chart.mem_source.mpr (same.self_of_nhds ▸ inside)
  refine ((((chart.toOpenPartialHomeomorph.continuousAt inSecond).comp secondContinuous).snd.inv.mul
    ((chart.toOpenPartialHomeomorph.continuousAt inFirst).comp firstContinuous).snd)).congr ?_
  filter_upwards [same,firstContinuous.preimage_mem_nhds (chart.open_source.mem_nhds inFirst)]
    with point sameBase inChart
  exact (bundle.divisionInChart law sameBase (chart.mem_source.mp inChart)).symm

end Principal

theorem theorem_9_2_5 (source : Principal G p) (target : Principal G q)
    (arrow : PrincipalArrow G X Y) (over : OverIdentity p q arrow) :
    ∃ inverse : PrincipalArrow G Y X, OverIdentity q p inverse ∧
      Function.LeftInverse inverse.val arrow.val ∧ Function.RightInverse inverse.val arrow.val := by
  have bijective : Function.Bijective arrow.val := by
    constructor
    · intro x y sameImage
      obtain ⟨g,rfl⟩ := source.transitive ((over x).symm.trans ((congrArg q sameImage).trans (over y)))
      rw [arrow.property] at sameImage
      have identity : g = 1 := target.cancel (sameImage.symm.trans (one_smul G _).symm)
      rw [identity,one_smul]
    · intro y
      obtain ⟨x,projects⟩ := source.surjective (q y)
      obtain ⟨g,formula⟩ := target.transitive ((over x).trans projects)
      exact ⟨g • x,(arrow.property g x).trans formula⟩
  let equivalence := Equiv.ofBijective arrow.val bijective
  have continuousInverse : Continuous equivalence.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨chart,inside,_⟩ := source.charts (q y)
    let origin (point : Y) := chart.toOpenPartialHomeomorph.symm (q point,1)
    have continuousOrigin : ContinuousAt origin y :=
      (chart.continuousAt_symm_prodMk_left inside).comp target.continuous.continuousAt
    have same : ∀ᶠ point in 𝓝 y, q (arrow.val (origin point)) = q point := by
      filter_upwards [target.continuous.continuousAt.preimage_mem_nhds
        (chart.open_baseSet.mem_nhds inside)] with point member
      rw [over]; exact chart.proj_symm_apply' member
    refine ((target.divisionContinuousAt (arrow.val.continuous.continuousAt.comp continuousOrigin)
      continuousAt_id same).smul continuousOrigin).congr ?_
    filter_upwards [same] with point projects
    apply bijective.1
    exact (arrow.property (target.division (arrow.val (origin point)) point) (origin point)).trans
      ((target.divide projects).trans (equivalence.apply_symm_apply point).symm)
  refine ⟨⟨⟨equivalence.symm,continuousInverse⟩,?_⟩,?_,equivalence.symm_apply_apply,equivalence.apply_symm_apply⟩
  · intro g point
    apply equivalence.injective
    exact (equivalence.apply_symm_apply (g • point)).trans
      ((arrow.property g (equivalence.symm point)).trans
        (congrArg (g • ·) (equivalence.apply_symm_apply point))).symm
  · intro point
    exact (over (equivalence.symm point)).symm.trans (congrArg q (equivalence.apply_symm_apply point))
abbrev PrincipalArrowIsomorphism := @theorem_9_2_5

theorem exercise_9_2_155 (bundle : Principal G p) :
    (∃ chart : X ≃ₜ B × G, (∀ point, (chart point).1 = p point) ∧
      ∀ (g : G) point, (chart (g • point)).2 = (chart point).2 * g⁻¹) ↔
    ∃ sectionMap : C(B,X), ∀ base, p (sectionMap base) = base := by
  constructor
  · rintro ⟨chart,over,_⟩
    exact p192_l15 (F := G) ⟨chart,over⟩
  rintro ⟨sectionMap,projects⟩
  let label (point : X) := bundle.division point (sectionMap (p point))
  have labelSpec (point) : label point • point = sectionMap (p point) :=
    bundle.divide (projects _).symm
  have continuousLabel : Continuous label :=
    continuous_iff_continuousAt.mpr fun _ =>
      bundle.divisionContinuousAt continuousAt_id
        (sectionMap.continuous.comp bundle.continuous).continuousAt
        (Filter.Eventually.of_forall fun _ => (projects _).symm)
  let chart : X ≃ₜ B × G := {
    toFun point := (p point,label point)
    invFun pair := pair.2⁻¹ • sectionMap pair.1
    left_inv point := by dsimp only; rw [← labelSpec point,inv_smul_smul]
    right_inv := by
      rintro ⟨base,g⟩
      have sameBase : p (g⁻¹ • sectionMap base) = base := (bundle.over _ _).trans (projects base)
      refine Prod.ext sameBase (bundle.cancel (x := g⁻¹ • sectionMap base) ?_)
      rw [labelSpec,sameBase,smul_inv_smul]
    continuous_toFun := bundle.continuous.prodMk continuousLabel
    continuous_invFun := continuous_snd.inv.smul (sectionMap.continuous.comp continuous_fst) }
  refine ⟨chart,fun _ => rfl,fun g point => bundle.cancel (x := g • point) ?_⟩
  change label (g • point) • (g • point) = (label point * g⁻¹) • (g • point)
  rw [labelSpec,bundle.over,mul_smul,inv_smul_smul,labelSpec]
abbrev PrincipalSectionCriterion := @exercise_9_2_155

end Laures.ABasicCourseInTopology.Chapter09
