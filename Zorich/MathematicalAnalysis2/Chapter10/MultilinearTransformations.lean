import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformations
import Mathlib.LinearAlgebra.Multilinear.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [Field K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [AddCommGroup Y] [Module K Y]

-- PDF 66:13–19. Fix all coordinates except i. In that one
-- coordinate require precisely the linearity of Definition 1.
def definition_10_2_2 (A : (∀ i, X i) → Y) : Prop :=
  ∀ (x : ∀ i, X i) (i : Fin n),
    definition_10_2_1 K (fun v : X i => A (Function.update x i v))

abbrev MultilinearTransformation := @definition_10_2_2

-- PDF 66:20–22. The book's collection ℒ(X₁,…,Xₙ;Y).
abbrev multilinearTransformations (X : Fin n → Type*) (Y : Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [AddCommGroup Y] [Module K Y] :=
  MultilinearMap K X Y

variable {K} {A : (∀ i, X i) → Y}

-- The coordinatewise axioms assemble into a multilinear map
-- without changing the given function on the direct product.
def definition_10_2_2.toMultilinearMap (linear : definition_10_2_2 K A) :
    multilinearTransformations K X Y :=
  MultilinearMap.mk' A (fun x i => (linear x i).additive)
    (fun x i => (linear x i).homogeneous)

theorem multilinearTransformation_iff_unique_map :
    definition_10_2_2 K A ↔
      ∃! L : multilinearTransformations K X Y, (L : (∀ i, X i) → Y) = A := by
  constructor
  · intro linear
    refine ⟨linear.toMultilinearMap, rfl, ?_⟩
    intro L same
    exact MultilinearMap.ext fun x => congrFun same x
  rintro ⟨L,rfl,_⟩ x i
  exact ⟨L.map_update_add x i, L.map_update_smul x i⟩

section OneVariable

variable (K : Type*) [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

-- PDF 66:23–26. Updating the only entry of a one-tuple replaces
-- the entire tuple. Thus no other fixed entries enter the test.
theorem oneVariableLinearity (A : (Fin 1 → V) → W) :
    definition_10_2_2 K A ↔ definition_10_2_1 K (fun v : V => A (fun _ => v)) := by
  constructor
  · intro linear
    simpa only [Function.update_eq_const_of_subsingleton] using! linear 0 0
  intro linear x i
  simpa only [Function.update_eq_const_of_subsingleton] using! linear

-- Identify each vector with the corresponding one-tuple and
-- recover it by taking the sole coordinate.
def p066_l23 (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    multilinearTransformations K (fun _ : Fin 1 => V) W ≃ (V →ₗ[K] W) where
  toFun A := by
    have linear : definition_10_2_2 K A :=
      fun x i => ⟨A.map_update_add x i, A.map_update_smul x i⟩
    exact ((oneVariableLinearity K A).mp linear).toLinearMap
  invFun L := by
    have linear : definition_10_2_2 K (fun x : Fin 1 → V => L (x 0)) :=
      (oneVariableLinearity K _).mpr ⟨map_add L, map_smul L⟩
    exact linear.toMultilinearMap
  left_inv A := by
    apply MultilinearMap.ext
    intro x
    change A (fun _ => x 0) = A x
    apply congrArg A
    funext i
    exact congrArg x (Subsingleton.elim 0 i)
  right_inv L := LinearMap.ext fun _ => rfl

abbrev OneVariableLinearMaps := @p066_l23

end OneVariable

end Zorich.MathematicalAnalysis2.Chapter10
