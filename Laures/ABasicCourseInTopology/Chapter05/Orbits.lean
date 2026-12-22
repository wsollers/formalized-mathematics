import Laures.ABasicCourseInTopology.Chapter05.Actions
import Mathlib.CategoryTheory.Category.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction

variable (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

def definition_5_1_9 (f : C(X,Y)) : Prop := ∀ (g : G) x, f (g • x) = g • f x
abbrev Equivariant := @definition_5_1_9

abbrev GMaps (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] := {f : C(X,Y) // definition_5_1_9 G f}

def idG : GMaps G X X := ⟨ContinuousMap.id X, fun _ _ => rfl⟩

def afterG {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    (f : GMaps G X Y) (k : GMaps G Y Z) : GMaps G X Z :=
  ⟨k.val.comp f.val, fun g x => (congrArg k.val (f.property g x)).trans (k.property g _)⟩

structure GSpace (G : Type*) [Group G] [TopologicalSpace G] where
  carrier : Type*
  [space : TopologicalSpace carrier]
  [action : MulAction G carrier]
  [joint : ContinuousSMul G carrier]

attribute [instance] GSpace.space GSpace.action GSpace.joint

def p096_l13 [TopologicalSpace G] : CategoryTheory.Category (GSpace G) where
  Hom A B := GMaps G A.carrier B.carrier
  id _ := idG G
  comp := afterG G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
abbrev ActionCategory := p096_l13

def p096_l14_space [TopologicalSpace G] (T : Type*) [TopologicalSpace T] : GSpace G := by
  letI : MulAction G T :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  exact { carrier := T, joint := ⟨continuous_snd⟩ }
abbrev SpaceWithTrivialAction := p096_l14_space

theorem p096_l14 [Subsingleton G] : (∀ g : G, ∀ x : X, g • x = x) ∧
    ∀ f : C(X,Y), definition_5_1_9 G f := by
  constructor
  · intro g x
    rw [Subsingleton.elim g 1, one_smul]
  · intro f g x
    rw [Subsingleton.elim g 1, one_smul, one_smul]
abbrev SingletonGroupMaps := @p096_l14

def definition_5_1_10_map [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] (x : X) : GMaps G G X :=
  ⟨⟨fun g => g • x, continuous_id.smul continuous_const⟩, fun g h => mul_smul g h x⟩
abbrev OrbitMap := @definition_5_1_10_map

abbrev definition_5_1_10_orbit (x : X) := orbit G x
abbrev PointOrbit := @definition_5_1_10_orbit

abbrev definition_5_1_10_stabilizer (x : X) := stabilizer G x
abbrev PointStabilizer := @definition_5_1_10_stabilizer

theorem p096_l20 (x : X) : range (fun g : G => g • x) = orbit G x ∧
    (fun g : G => g • x) ⁻¹' {x} = (stabilizer G x : Set G) := ⟨rfl, rfl⟩
abbrev OrbitAndFiber := @p096_l20

def definition_5_1_10_free (X : Type*) [MulAction G X] := ∀ x : X, stabilizer G x = ⊥
abbrev Free := definition_5_1_10_free

theorem p096_l22 (h : Free G X) (x : X) :
    BijOn (fun g : G => g • x) univ (orbit G x) := by
  refine ⟨fun g _ => ⟨g,rfl⟩, ?_, ?_⟩
  · intro g _ k _ e
    change g • x = k • x at e
    have a : k⁻¹ * g ∈ stabilizer G x := by
      change (k⁻¹ * g) • x = x
      rw [mul_smul, e, inv_smul_smul]
    rw [h x, Subgroup.mem_bot, inv_mul_eq_one] at a
    exact a.symm
  · rintro _ ⟨g,rfl⟩
    exact ⟨g,mem_univ _,rfl⟩
abbrev FreeOrbitBijection := @p096_l22

abbrev definition_5_1_10_quotient (X : Type*) [MulAction G X] := Quotient (orbitRel G X)
abbrev OrbitSpace := definition_5_1_10_quotient
abbrev project : X → OrbitSpace G X := Quotient.mk (orbitRel G X)

theorem p096_l26 : IsQuotientMap (project G (X := X)) := isQuotientMap_quotient_mk'
abbrev OrbitIdentification := @p096_l26

theorem p096_l27 (U : Set X) : project G ⁻¹' (project G '' U) = ⋃ g : G, (g • ·) '' U :=
  quotient_preimage_image_eq_union_mul (G := G) U
abbrev SaturationByTranslates := @p096_l27

theorem remark_5_1_11 [ContinuousConstSMul G X] : IsOpenMap (project G (X := X)) :=
  isOpenMap_quotient_mk'_mul
abbrev OrbitProjectionOpen := @remark_5_1_11

def exercise_5_1_86 (f : GMaps G X Y) : C(OrbitSpace G X, OrbitSpace G Y) where
  toFun := Quotient.map f.val (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,(f.property g y).symm⟩)
  continuous_toFun := (p096_l26 G).continuous_iff.mpr
    ((p096_l26 G).continuous.comp f.val.continuous)
abbrev InducedOrbitMap := @exercise_5_1_86

omit [MulAction G Y] in
theorem orbitHomeo {f : X → Y} (hq : IsQuotientMap f)
    (he : ∀ x y, f x = f y ↔ ∃ g : G, g • y = x) :
    ∃ e : OrbitSpace G X ≃ₜ Y, ∀ x, e (project G x) = f x := by
  let F : OrbitSpace G X → Y := Quotient.lift f (fun x y h => (he x y).mpr h)
  have hinj : Function.Injective F := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound ((he x y).mp h)
  have hF : IsQuotientMap F := (p096_l26 G).of_comp_isQuotientMap hq
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hF,hinj⟩).homeomorph F, fun _ => rfl⟩

end Laures.ABasicCourseInTopology.Chapter05
