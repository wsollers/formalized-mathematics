import Laures.ABasicCourseInTopology.Chapter05.Homogeneous
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction
variable {G : Type*} [Group G] (H : Subgroup G)
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

abbrev definition_5_2_5_element (X : Type*) [MulAction G X] (g : G) := fixedBy X g
abbrev ElementFixedSet := @definition_5_2_5_element

abbrev definition_5_2_5_subgroup (X : Type*) [MulAction G X] := fixedPoints H X
abbrev SubgroupFixedSet := @definition_5_2_5_subgroup

theorem p101_l32 : fixedPoints H X = ⋂ h : H, fixedBy X h := fixed_eq_iInter_fixedBy H X
abbrev FixedIntersection := @p101_l32

abbrev Two := Fin 2 → ℝ
abbrev Three := Two × ℝ

def blockTwo : (Two ≃ₗ[ℝ] Two) →* (Three ≃ₗ[ℝ] Three) where
  toFun A := A.prodCongr (LinearEquiv.refl ℝ ℝ)
  map_one' := LinearEquiv.ext (fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext (fun _ => rfl)

def example_5_2_6_subgroup : (Two ≃ₗ[ℝ] Two) ≃* blockTwo.range :=
  MonoidHom.ofInjective (f := blockTwo) fun A B h => LinearEquiv.ext fun x =>
    congrArg (fun f : Three ≃ₗ[ℝ] Three => (f (x,0)).1) h
abbrev PlaneBlockSubgroup := example_5_2_6_subgroup

theorem example_5_2_6_axis :
    {x : Three | ∀ g : blockTwo.range, g.val x = x} = {x | x.1 = 0} := by
  ext x
  constructor
  · intro h
    let a : Two ≃ₗ[ℝ] Two := LinearEquiv.neg ℝ
    have e : -x.1 = x.1 := congrArg Prod.fst (h ⟨blockTwo a,⟨a,rfl⟩⟩)
    funext i
    have hi : -(x.1 i) = x.1 i := congrFun e i
    change x.1 i = 0
    linarith
  · rintro (hx : x.1 = 0) ⟨g,A,rfl⟩
    exact Prod.ext (show A x.1 = x.1 by rw [hx,map_zero]) rfl
abbrev PlaneBlockFixedAxis := example_5_2_6_axis

theorem exercise_5_2_94 [T2Space X] [ContinuousConstSMul G X] :
    IsClosed (fixedPoints H X) := by
  rw [p101_l32]
  exact isClosed_iInter fun h => isClosed_eq (continuous_const_smul (h : G)) continuous_id
abbrev FixedSetsClosed := @exercise_5_2_94

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [ContinuousSMul G Y]

def atIdentity (f : GMaps G (G ⧸ H) X) : fixedPoints H X :=
  ⟨f.val (coset H 1), fun h => by
    change h.val • f.val (coset H 1) = _
    rw [← f.property]
    exact congrArg f.val (show coset H (h.val*1) = coset H 1 by
      rw [mul_one, QuotientGroup.eq]; simpa using h.property)⟩

def followOrbit (x : fixedPoints H X) : GMaps G (G ⧸ H) X := by
  let f : G ⧸ H → X := Quotient.lift (fun g : G => g • x.val) fun a b hab => by
    have he : (a⁻¹*b) • x.val = x.val :=
      x.property ⟨_, QuotientGroup.leftRel_apply.mp hab⟩
    exact (congrArg (a • ·) he).symm.trans (by rw [← mul_smul,mul_inv_cancel_left])
  refine ⟨⟨f, (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (continuous_id.smul continuous_const)⟩, fun g q => ?_⟩
  obtain ⟨a,rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective q
  exact mul_smul g a x.val

theorem p102_l15 :
    Continuous (fun p : fixedPoints H X × (G ⧸ H) => (followOrbit H p.1).val p.2) := by
  have h : IsOpenQuotientMap (Prod.map (id : fixedPoints H X → _) (coset H)) :=
    IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  exact h.continuous_comp_iff.mp
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
abbrev JointCosetEvaluation := @p102_l15

def fixedOrbitHomeo (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    GMaps G (G ⧸ H) X ≃ₜ fixedPoints H X where
  toFun := atIdentity H
  invFun := followOrbit H
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    obtain ⟨g,rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective q
    change g • f.val (coset H 1) = f.val (coset H g)
    rw [← f.property]
    exact congrArg f.val (show coset H (g*1) = coset H g by rw [mul_one])
  right_inv x := Subtype.ext (one_smul G x.val)
  continuous_toFun := ((continuous_eval_const (coset H 1)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (ContinuousMap.continuous_of_continuous_uncurry
    (fun x => (followOrbit H x).val) (p102_l15 H)).subtype_mk _

def theorem_5_2_7 [CompactSpace G] (h : IsClosed (H : Set G))
    (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    GMaps G (G ⧸ H) X ≃ₜ fixedPoints H X := fixedOrbitHomeo H X
abbrev HomogeneousMapsAsFixedPoints := @theorem_5_2_7

def restrictFixed (f : GMaps G X Y) (x : fixedPoints H X) : fixedPoints H Y :=
  ⟨f.val x.val, fun h => (f.property h.val x.val).symm.trans (congrArg f.val (x.property h))⟩

theorem p102_l18 (f : GMaps G X Y) : Continuous (restrictFixed H f) ∧
    Continuous (fun k : GMaps G (G ⧸ H) X => afterG G k f) ∧
    ∀ k : GMaps G (G ⧸ H) X, atIdentity H (afterG G k f) = restrictFixed H f (atIdentity H k) :=
  ⟨(f.val.continuous.comp continuous_subtype_val).subtype_mk _,
    ((ContinuousMap.continuous_postcomp f.val).comp continuous_subtype_val).subtype_mk _,
    fun _ => rfl⟩
abbrev EvaluationNaturality := @p102_l18

theorem p102_l21 (f : GMaps G X Y) (x : fixedPoints H X) :
    followOrbit H (restrictFixed H f x) = afterG G (followOrbit H x) f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro q
  obtain ⟨g,rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective q
  exact (f.property g x.val).symm
abbrev OrbitNaturality := @p102_l21

end Laures.ABasicCourseInTopology.Chapter05
