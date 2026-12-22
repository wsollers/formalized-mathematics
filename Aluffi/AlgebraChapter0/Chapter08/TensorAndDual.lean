import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Flat.Basic

noncomputable section
open scoped TensorProduct DirectSum Matrix
open CategoryTheory CategoryTheory.Limits
universe u
variable {R : Type u} [CommRing R] {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
namespace Aluffi.AlgebraChapter0.Chapter08

theorem lemma_8_1_17 {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.IsRightAdjoint]
    (J : Type*) [Category J] : PreservesLimitsOfShape J F := inferInstance
abbrev RightAdjointsPreserveLimits := @lemma_8_1_17

theorem lemma_8_2_3 (b : M →ₗ[R] N →ₗ[R] P) :
    ∃! f : (M ⊗[R] N) →ₗ[R] P, ∀ m n, f (m ⊗ₜ[R] n) = b m n :=
  ⟨TensorProduct.lift b, fun _ _ => rfl, fun _ h => TensorProduct.lift.unique h⟩
abbrev TensorUniversalProperty := @lemma_8_2_3

theorem p527_l09 (m m' : M) (n n' : N) (r : R) :
    m ⊗ₜ[R] (n + n') = m ⊗ₜ[R] n + m ⊗ₜ[R] n' ∧
    (m + m') ⊗ₜ[R] n = m ⊗ₜ[R] n + m' ⊗ₜ[R] n ∧
    (r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n) ∧ r • (m ⊗ₜ[R] n) = (r • m) ⊗ₜ[R] n :=
  ⟨TensorProduct.tmul_add _ _ _, TensorProduct.add_tmul _ _ _,
    TensorProduct.smul_tmul _ _ _, TensorProduct.smul_tmul' _ _ _⟩
abbrev TensorBilinearity := @p527_l09

theorem p527_l28 (f g : (M ⊗[R] N) →ₗ[R] P) (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) :
    f = g := TensorProduct.ext' h
abbrev PureTensorExtensionality := @p527_l28

theorem p527_l41 {L : Type*} [AddCommGroup L] [Module R L] (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (g.comp f).rTensor L = (g.rTensor L).comp (f.rTensor L) :=
  TensorProduct.ext' fun _ _ => rfl
abbrev TensorComposition := @p527_l41

theorem lemma_8_2_4 (A X Y Z : Type*) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z] :
    Nonempty ((X →ₗ[A] Y →ₗ[A] Z) ≃ₗ[A] ((X ⊗[A] Y) →ₗ[A] Z)) :=
  ⟨TensorProduct.lift.equiv (RingHom.id A) X Y Z⟩
abbrev TensorHomAdjunction := @lemma_8_2_4

theorem corollary_8_2_6 (A X Y Z : Type*) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z] :
    Nonempty (((X × Y) ⊗[A] Z) ≃ₗ[A] ((X ⊗[A] Z) × (Y ⊗[A] Z))) :=
  ⟨TensorProduct.prodLeft A A X Y Z⟩
abbrev DistributeTensorSum := @corollary_8_2_6

theorem corollary_8_2_8 (I : Ideal R) (X : Type*) [AddCommGroup X] [Module R X] :
    Nonempty (((R ⧸ I) ⊗[R] X) ≃ₗ[R] (X ⧸ (I • (⊤ : Submodule R X)))) :=
  ⟨TensorProduct.quotTensorEquivQuotSMul X I⟩
abbrev TensorQuotientRing := @corollary_8_2_8

theorem exercise_8_2_11 (b : M →ₗ[R] N →ₗ[R] P) (g : (M ⊗[R] N) →ₗ[R] P) (x : M) (y : N) :
    let e := TensorProduct.lift.equiv (RingHom.id R) M N P
    e b (x ⊗ₜ[R] y) = b x y ∧ e.symm g x y = g (x ⊗ₜ[R] y) := ⟨rfl, rfl⟩
abbrev TensorHomInverse := @exercise_8_2_11

theorem exercise_8_2_13 {ι : Type*} (A : Type*) [CommRing A] (X : ι → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] [∀ i, Module.Flat A (X i)] :
    Module.Flat A (⨁ i, X i) := inferInstance
abbrev FlatDirectSum := @exercise_8_2_13

theorem p561_l10 (f : Module.Dual R M) (n : N) (m : M) :
    dualTensorHom R M N (f ⊗ₜ[R] n) m = f m • n := dualTensorHom_apply f m n
abbrev EvaluationOnTensors := @p561_l10

theorem lemma_8_5_15 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose f) =
      (LinearMap.toMatrix b c f)ᵀ := LinearMap.toMatrix_transpose f
abbrev DualMatrixTranspose := @lemma_8_5_15

theorem exercise_8_5_10 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (f : M →ₗ[R] N) (i : ι) (j : κ) :
    LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose f) i j =
      LinearMap.toMatrix b c f j i := by rw [lemma_8_5_15 b c f, Matrix.transpose_apply]
abbrev DualMatrixEntry := @exercise_8_5_10

theorem lemma_8_6_2 (A X : Type u) [CommRing A] [AddCommGroup X] [Module A X] :
    Module.Projective A X ↔ ∀ {Y Z : Type u} [AddCommGroup Y] [AddCommGroup Z]
      [Module A Y] [Module A Z] (f : Y →ₗ[A] Z) (g : X →ₗ[A] Z),
      Function.Surjective f → ∃ h : X →ₗ[A] Y, f.comp h = g := by
  constructor
  · intro h Y Z _ _ _ _ f g hf
    exact Module.projective_lifting_property f g hf
  · exact Module.Projective.of_lifting_property
abbrev ProjectivityCriterion := @lemma_8_6_2

theorem p570_l44 (A X : Type u) [CommRing A] [AddCommGroup X] [Module A X] :
    Module.Projective A X ↔ ∃ (Y : Type u) (_ : AddCommMonoid Y) (_ : Module A Y)
      (_ : Module.Free A Y) (i : X →ₗ[A] Y) (s : Y →ₗ[A] X), s.comp i = LinearMap.id :=
  Module.Projective.iff_split
abbrev ProjectiveRetract := @p570_l44

theorem corollary_8_6_5 (A X Y : Type*) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [Module.Projective A X] [Module.Projective A Y] :
    Module.Projective A (X × Y) ∧ Module.Projective A (X ⊗[A] Y) ∧ Module.Flat A X :=
  ⟨inferInstance, inferInstance, inferInstance⟩
abbrev ProjectiveClosure := @corollary_8_6_5

theorem theorem_8_6_6 (A X : Type u) [CommRing A] [AddCommGroup X] [Module A X] :
    Module.Injective A X ↔ Module.Baer A X := Module.Baer.iff_injective.symm
abbrev BaerCriterion := @theorem_8_6_6

end Aluffi.AlgebraChapter0.Chapter08
