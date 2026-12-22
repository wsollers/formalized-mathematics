import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Appendix
open ExteriorAlgebra Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A.13.2.2 · Anticommutation on elements of degree one. -/
theorem p377_l03 (R : Type*) [CommRing R] [Module R M] (x y : M) :
    ι R x * ι R y + ι R y * ι R x = 0 := ι_add_mul_swap x y
abbrev ExteriorAnticommutation := @p377_l03

/-- A.13.2.3 · Associativity of the exterior product. -/
theorem p377_l06 (x y z : ExteriorAlgebra R M) : (x * y) * z = x * (y * z) := mul_assoc x y z
abbrev ExteriorAssociativity := @p377_l06

/-- A.13.3 · Homogeneous part in the exterior quotient algebra. -/
abbrev p379_l09 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) := exteriorPower R n M
abbrev ExteriorPowerModule := @p379_l09

/-- A.13.7 · A repeated vector kills an exterior monomial. -/
theorem p382_l21 (R : Type*) [CommRing R] [Module R M] {n : ℕ} {v : Fin n → M} (h : ¬Function.Injective v) :
    ιMulti R n v = 0 := ιMulti_eq_zero_of_not_inj h
abbrev RepeatedWedge := @p382_l21

/-- A.14.1.2 · Pair two decomposable degree-n words by the determinant of evaluations. -/
def p383_l28 {n : ℕ} (v : Fin n → M) (φ : Fin n → Dual R M) : R :=
  Matrix.det (Matrix.of fun i j => φ j (v i))
abbrev ExteriorDeterminantPair := @p383_l28

/-- A.15.3 · Transpose right exterior multiplication on the algebra dual. -/
def p385_l28 (z : ExteriorAlgebra R M) := (LinearMap.mulRight R z).dualMap
abbrev RightContraction := @p385_l28

/-- A.15.4.1 · Successive insertion corresponds to ordered multiplication. -/
theorem p386_l04 (z w : ExteriorAlgebra R M) (φ : Dual R (ExteriorAlgebra R M)) :
    RightContraction z (RightContraction w φ) = RightContraction (z * w) φ := by
  apply LinearMap.ext
  intro u
  exact congrArg φ (mul_assoc u z w)
abbrev InteriorComposition := @p386_l04

/-- A.15.4.2 · Inserting the same vector twice gives zero. -/
theorem p386_l14 (x : M) (φ : Dual R (ExteriorAlgebra R M)) :
    RightContraction (ι R x) (RightContraction (ι R x) φ) = 0 := by
  rw [InteriorComposition, ι_sq_zero]
  apply LinearMap.ext
  intro u
  change φ (u * 0) = 0
  rw [mul_zero, map_zero]
abbrev RepeatedInteriorZero := @p386_l14

/-- A.16.1 · Alternation forces skew symmetry without dividing by two. -/
theorem p386_l23 {B : LinearMap.BilinForm R M} (h : B.IsAlt) (x y : M) : -B x y = B y x := h.neg_eq x y
abbrev AlternatingSkew := @p386_l23

/-- A.16.3 · The restricted form vanishes on every pair in the submodule. -/
def p388_l09 (B : LinearMap.BilinForm R M) (U : Submodule R M) := ∀ x ∈ U, ∀ y ∈ U, B x y = 0
abbrev TotallyIsotropic := @p388_l09

/-- A.16.3 · Every singly generated submodule is totally isotropic for an alternating form. -/
theorem p388_l10 {B : LinearMap.BilinForm R M} (h : B.IsAlt) (x : M) :
    TotallyIsotropic B (Submodule.span R {x}) := by
  intro y hy z hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul, map_smul B, LinearMap.smul_apply, h.self_eq_zero, smul_zero, smul_zero]
abbrev IsotropicLine := @p388_l10

/-- A.16.4 · A linear automorphism preserving the specified form. -/
def p388_l15 (B : LinearMap.BilinForm R M) (g : M ≃ₗ[R] M) := ∀ x y, B (g x) (g y) = B x y
abbrev SymplecticAutomorphism := @p388_l15

/-- A.17.2–3 · The symmetric product is commutative and associative. -/
theorem p389_l21 (a b c : SymmetricAlgebra R M) : a * b = b * a ∧ a * b * c = a * (b * c) :=
  ⟨mul_comm a b, mul_assoc a b c⟩
abbrev SymmetricAlgebraLaws := @p389_l21

end Dieudonne.TreatiseOnAnalysis3.Appendix
