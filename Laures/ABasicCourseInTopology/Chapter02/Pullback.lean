import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Set

variable {X Y B T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace T]

abbrev definition_2_2_6 (p : C(X,B)) (q : C(Y,B)) :=
  {z : X × Y // p z.1 = q z.2}
abbrev FiberProduct := @definition_2_2_6

def leftProjection (p : C(X,B)) (q : C(Y,B)) : C(FiberProduct p q,X) :=
  ⟨fun z => z.val.1, continuous_subtype_val.fst⟩

def rightProjection (p : C(X,B)) (q : C(Y,B)) : C(FiberProduct p q,Y) :=
  ⟨fun z => z.val.2, continuous_subtype_val.snd⟩

theorem p036_l09 (p : C(X,B)) (q : C(Y,B)) :
    p ∘ leftProjection p q = q ∘ rightProjection p q := funext fun z => z.property
abbrev CommutingProjections := @p036_l09

def example_2_2_7_product [Unique B] (p : C(X,B)) (q : C(Y,B)) :
    FiberProduct p q ≃ₜ X × Y where
  toFun := Subtype.val
  invFun z := ⟨z, Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
abbrev ProductOverPoint := @example_2_2_7_product

abbrev pointInclusion (b : B) : C(({b} : Set B), B) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def example_2_2_7_fiber (b : B) (q : C(Y,B)) :
    FiberProduct (pointInclusion b) q ≃ₜ {y : Y // q y = b} where
  toFun z := ⟨z.val.2, z.property.symm.trans z.val.1.property⟩
  invFun y := ⟨(⟨b,rfl⟩,y.val), y.property.symm⟩
  left_inv z := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
abbrev FiberOverPoint := @example_2_2_7_fiber

theorem theorem_2_2_8 (p : C(X,B)) (q : C(Y,B)) (f : C(T,X)) (g : C(T,Y))
    (h : p ∘ f = q ∘ g) :
    ∃! k : C(T,FiberProduct p q), leftProjection p q ∘ k = f ∧
      rightProjection p q ∘ k = g := by
  refine ⟨⟨fun t => ⟨(f t,g t),congrFun h t⟩,
    (f.continuous.prodMk g.continuous).subtype_mk _⟩, ⟨rfl,rfl⟩, ?_⟩
  rintro k ⟨h₁,h₂⟩
  exact ContinuousMap.ext fun t => Subtype.ext (Prod.ext (congrFun h₁ t) (congrFun h₂ t))
abbrev PullbackUniversalProperty := @theorem_2_2_8

abbrev p037_l07 (p : C(X,B)) (f : C(T,B)) : C(FiberProduct f p,T) := leftProjection f p
abbrev BaseChange := @p037_l07

end Laures.ABasicCourseInTopology.Chapter02
