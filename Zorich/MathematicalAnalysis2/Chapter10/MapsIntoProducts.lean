import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformations
import Mathlib.LinearAlgebra.Pi

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [Field K] {X : Type*} {n : ℕ} {Y : Fin n → Type*}
  [AddCommGroup X] [Module K X] [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

-- PDF 68:18–27. Evaluate both identities in Definition 1 at i.
-- Addition and scalar multiplication on the product act coordinatewise.
def outputComponent {A : X → (∀ i, Y i)} (linear : definition_10_2_1 K A)
    (i : Fin n) : X →ₗ[K] Y i where
  toFun x := A x i
  map_add' x y := congrFun (linear.additive x y) i
  map_smul' c x := congrFun (linear.homogeneous c x) i

-- The components recover each output tuple. Conversely, the two
-- identities hold for the tuple as soon as they hold in every slot.
theorem example_10_2_10 (K : Type*) [Field K] [Module K X] [∀ i, Module K (Y i)]
    (A : X → (∀ i, Y i)) :
    definition_10_2_1 K A ↔
      ∃ components : ∀ i, X →ₗ[K] Y i, ∀ x, A x = fun i => components i x := by
  constructor
  · intro linear
    exact ⟨outputComponent linear, fun _ => rfl⟩
  rintro ⟨components, expansion⟩
  constructor
  · intro x y
    rw [expansion, expansion x, expansion y]
    exact funext fun i => map_add (components i) x y
  intro c x
  rw [expansion, expansion x]
  exact funext fun i => map_smul (components i) c x

abbrev LinearMapsIntoProducts := @example_10_2_10

end Zorich.MathematicalAnalysis2.Chapter10
