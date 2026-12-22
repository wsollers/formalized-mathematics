import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Appendix
open scoped TensorProduct
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A.10.3 · Unique factorization through a binary tensor product. -/
theorem p369_l24 (u : M →ₗ[R] N →ₗ[R] P) :
    ∃! v : (M ⊗[R] N) →ₗ[R] P, ∀ x y, v (x ⊗ₜ[R] y) = u x y :=
  ⟨TensorProduct.lift u, fun _ _ => rfl, fun _ h => TensorProduct.lift.unique h⟩
abbrev BilinearUniversalProperty := @p369_l24

/-- A.10.4.1 · Associativity on generating tensors. -/
theorem p370_l07 (R : Type*) [CommRing R] [Module R M] [Module R N] [Module R P] (x : M) (y : N) (z : P) :
    TensorProduct.assoc R M N P ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z) := rfl
abbrev TensorAssociator := @p370_l07

/-- A.10.4.2 · Distribution over a two-term direct sum. -/
theorem p370_l12 (R : Type*) [CommRing R] [Module R M] [Module R N] [Module R P] (x : M) (y : N) (z : P) :
    TensorProduct.prodRight R R M N P (x ⊗ₜ[R] (y, z)) = (x ⊗ₜ[R] y, x ⊗ₜ[R] z) := rfl
abbrev TensorDistributivity := @p370_l12

/-- A.10.5 · Apply two linear maps to the corresponding factors. -/
theorem p370_l20 (f : M →ₗ[R] N) (g : N →ₗ[R] P) (x : M) (y : N) :
    TensorProduct.map f g (x ⊗ₜ[R] y) = f x ⊗ₜ[R] g y := rfl
abbrev TensorMaps := @p370_l20

/-- A.11.1 · Tensor powers; degrees zero and one use their canonical identifications. -/
abbrev p372_l11 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) := TensorPower R n M
abbrev TensorPowerModule := @p372_l11

/-- A.11.1 · Covariant factors precede contravariant factors. -/
abbrev p372_l17 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (p q : ℕ) :=
  TensorPower R q (Module.Dual R M) ⊗[R] TensorPower R p M
abbrev MixedTensor := @p372_l17

/-- A.11.3 · Evaluate the contraction in bidegree (1,1) on pure tensors, vector first. -/
theorem p373_l19 (x : M) (φ : Module.Dual R M) :
    TensorProduct.lift (Module.Dual.eval R M) (x ⊗ₜ[R] φ) = φ x := rfl
abbrev SimpleContraction := @p373_l19

/-- A.12.1 · A degree-two tensor is symmetric if fixed by the transposition. -/
def p374_l38 (R : Type*) [CommRing R] [Module R M] (z : M ⊗[R] M) := TensorProduct.comm R M M z = z
abbrev SymmetricBilinearTensor := @p374_l38

/-- A.12.1 · The alternating sign action in degree two. -/
def p374_l38_skew (R : Type*) [CommRing R] [Module R M] (z : M ⊗[R] M) := TensorProduct.comm R M M z = -z
abbrev SkewBilinearTensor := @p374_l38_skew

/-- A.12.2 · The unnormalized two-term symmetrization is fixed by transposition. -/
theorem p375_l10 (R : Type*) [CommRing R] [Module R M] (x y : M) :
    SymmetricBilinearTensor R (x ⊗ₜ[R] y + y ⊗ₜ[R] x) := by
  change TensorProduct.comm R M M _ = _
  rw [map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]
abbrev SymmetricSum := @p375_l10

end Dieudonne.TreatiseOnAnalysis3.Appendix
