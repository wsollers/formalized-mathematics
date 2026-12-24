import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Field.Defs

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [Field K] {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

-- PDF 66:6–12. The same scalar acts in the domain and codomain.
structure definition_10_2_1 (A : X → Y) : Prop where
  additive : ∀ x₁ x₂, A (x₁ + x₂) = A x₁ + A x₂
  homogeneous : ∀ (c : K) x, A (c • x) = c • A x

abbrev LinearTransformation := definition_10_2_1

variable {K} {A : X → Y}

-- Keep A itself as the underlying function, so Ax is ordinary application.
def definition_10_2_1.toLinearMap (linear : definition_10_2_1 K A) : X →ₗ[K] Y where
  toFun := A
  map_add' := linear.additive
  map_smul' := linear.homogeneous

theorem linearTransformation_iff_unique_map :
    definition_10_2_1 K A ↔ ∃! L : X →ₗ[K] Y, (L : X → Y) = A := by
  constructor
  · intro linear
    refine ⟨linear.toLinearMap, rfl, ?_⟩
    intro L same
    exact LinearMap.ext fun x => congrFun same x
  rintro ⟨L,rfl,_⟩
  exact ⟨map_add L, map_smul L⟩

end Zorich.MathematicalAnalysis2.Chapter10
