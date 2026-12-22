import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open Function Set
open scoped TensorProduct
variable {B X F Y : Type*}

/-- 16.12.1 · Fiber of a projection. -/
abbrev p095_l17 (π : X → B) (b : B) := ↥(π ⁻¹' {b})
abbrev FiberOver := @p095_l17

/-- 16.12.1 · Pointwise lifting condition; no topology is required. -/
def p095_l33 (π : X → B) (f : Y → B) (g : Y → X) := ∀ y, π (g y) = f y
abbrev LiftsMap := @p095_l33

/-- 16.12.3 · Fibers of the product projection identify canonically with the second factor. -/
def p096_l33 (F : Type*) (b : B) : FiberOver (@Prod.fst B F) b ≃ F where
  toFun x := x.val.2
  invFun y := ⟨(b, y), rfl⟩
  left_inv x := Subtype.ext (Prod.ext (show b = x.val.1 from Eq.symm x.property) rfl)
  right_inv _ := rfl
abbrev TrivialFiberEquivalence := @p096_l33

/-- 16.12.6 · A section need not be continuous. -/
abbrev p098_l14 (π : X → B) (s : B → X) := LeftInverse π s
abbrev BundleSection := @p098_l14

/-- 16.12.6 · Every section is injective. -/
theorem p098_l18 {π : X → B} {s : B → X} (h : BundleSection π s) : Injective s := h.injective
abbrev SectionInjective := @p098_l18

/-- 16.12.6 · Sections of a product correspond bijectively to functions into its fiber. -/
theorem p098_l25 {s : B → B × F} (h : BundleSection Prod.fst s) :
    ∃! f : B → F, ∀ x, s x = (x, f x) := by
  refine ⟨fun x => (s x).2, fun x => Prod.ext (h x) rfl, ?_⟩
  intro g hg
  exact funext fun x => (congrArg Prod.snd (hg x)).symm
abbrev ProductSectionGraph := @p098_l25

/-- 16.13.1 · Fiber-coordinate changes compose on triple overlaps, for a common model fiber. -/
theorem p105_l24 [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F] {π : X → B}
    (u v w : Bundle.Trivialization F π) {b : B} (hu : b ∈ u.baseSet) (hv : b ∈ v.baseSet) (x : F) :
    v.coordChange w b (u.coordChange v b x) = u.coordChange w b x :=
  u.coordChange_coordChange v w hu hv x
abbrev TransitionCocycle := @p105_l24

variable {k : Type*} [Field k] {E D : B → Type*}
  [∀ b, AddCommGroup (E b)] [∀ b, Module k (E b)]
  [∀ b, AddCommGroup (D b)] [∀ b, Module k (D b)]

/-- 16.15.1 · The zero section in dependent fiber notation. -/
def p124_l12 (E : B → Type*) [∀ b, Zero (E b)] : ∀ b, E b := fun _ => 0
abbrev BundleZeroSection := @p124_l12

/-- 16.15.1 · Rank of a vector bundle at a point. -/
abbrev p124_l35 (k : Type*) [Field k] (E : B → Type*) [∀ b, AddCommGroup (E b)]
    [∀ b, Module k (E b)] (b : B) := Module.finrank k (E b)
abbrev FiberRank := @p124_l35

/-- 16.16.1 · A finite direct sum has product fibers. -/
abbrev p133_l07 (E D : B → Type*) (b : B) := E b × D b
abbrev FiberwiseDirectSum := @p133_l07

/-- 16.16.1 · Tensor product of the given fibers over the same base point. -/
abbrev p133_l07_tensor (k : Type*) [Field k] (E D : B → Type*) [∀ b, AddCommGroup (E b)]
    [∀ b, Module k (E b)] [∀ b, AddCommGroup (D b)] [∀ b, Module k (D b)]
    (b : B) := E b ⊗[k] D b
abbrev FiberwiseTensor := @p133_l07_tensor

/-- 16.17.2 · Form the quotient of each fiber by the specified subspace. -/
abbrev p140_l10 (S : ∀ b, Submodule k (E b)) (b : B) := E b ⧸ S b
abbrev QuotientFibers := @p140_l10

/-- 16.17.4 · Rank of the fiber map. -/
abbrev p141_l03 (u : ∀ b, E b →ₗ[k] D b) (b : B) := Module.finrank k (LinearMap.range (u b))
abbrev MorphismRank := @p141_l03

/-- 16.18.1 · Linearize a family of fiberwise bilinear maps, without a smoothness assertion. -/
theorem p144_l03 {P : B → Type*} [∀ b, AddCommGroup (P b)] [∀ b, Module k (P b)]
    (u : ∀ b, E b →ₗ[k] D b →ₗ[k] P b) :
    ∃ v : ∀ b, (E b ⊗[k] D b) →ₗ[k] P b, ∀ b x y, v b (x ⊗ₜ[k] y) = u b x y :=
  ⟨fun b => TensorProduct.lift (u b), fun _ _ _ => rfl⟩
abbrev FiberwiseBilinearFactorization := @p144_l03

/-- 16.19 · Reindex each fiber along the base map. -/
abbrev p150_l19 (E : B → Type*) (f : X → B) := E ∘ f
abbrev PullbackFibers := @p150_l19

end Dieudonne.TreatiseOnAnalysis3.Chapter16
