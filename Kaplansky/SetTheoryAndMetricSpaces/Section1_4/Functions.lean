import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Section 1.4: Functions
Native function types and Mathlib notions, including their empty-domain cases. -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4
universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

abbrev function (α : Type u) (β : Type v) := α → β
abbrev FunctionType := function
abbrev range := @Set.range
abbrev FunctionRange := @range
abbrev injective := @Function.Injective
abbrev InjectiveFunction := @injective
abbrev surjective := @Function.Surjective
abbrev SurjectiveFunction := @surjective
abbrev bijective := @Function.Bijective
abbrev BijectiveFunction := @bijective
abbrev identityFunction := @id
abbrev IdentityFunction := @identityFunction
abbrev composition := @Function.comp
abbrev FunctionComposition := @composition
abbrev pointwiseProduct [Mul β] (g f : α → β) := g * f
abbrev PointwiseProduct := @pointwiseProduct
abbrev inverse := @Equiv.symm
abbrev InverseBijection := @inverse
abbrev image := @Set.image
abbrev DirectImage := @image
abbrev preimage := @Set.preimage
abbrev InverseImage := @preimage
abbrev fiber (f : α → β) (b : β) := f ⁻¹' {b}
abbrev FunctionFiber := @fiber
abbrev orderIsomorphism := @OrderIso
abbrev OrderIsomorphism := @orderIsomorphism
abbrev iterate := @Nat.iterate
abbrev FunctionIterate := @iterate
abbrev locallyPeriodic (f : α → α) := Function.periodicPts f = Set.univ
abbrev LocallyPeriodicFunction := @locallyPeriodic
abbrev characteristicFunction (S : Set α) : α → ℤ := S.indicator (fun _ => 1)
abbrev CharacteristicFunction := @characteristicFunction

theorem functionSurjectiveOntoRange (f : α → β) :
    Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
abbrev FunctionSurjectiveOntoRange := @functionSurjectiveOntoRange

theorem identityBijective : Function.Bijective (id : α → α) := Function.bijective_id
abbrev IdentityBijective := @identityBijective

theorem compositionAssociative (f : α → β) (g : β → γ) (h : γ → δ) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
abbrev CompositionAssociative := @compositionAssociative

theorem inverseLeftIdentity (e : α ≃ β) : e.symm ∘ e = id := funext e.symm_apply_apply
abbrev InverseLeftIdentity := @inverseLeftIdentity

theorem inverseRightIdentity (e : α ≃ β) : e ∘ e.symm = id := funext e.apply_symm_apply
abbrev InverseRightIdentity := @inverseRightIdentity

theorem noninjectiveHasNoLeftInverse (f : α → β) (hf : ¬ Function.Injective f) :
    ¬ ∃ g : β → α, Function.LeftInverse g f := fun ⟨_, h⟩ => hf h.injective
abbrev NoninjectiveHasNoLeftInverse := @noninjectiveHasNoLeftInverse

theorem nonsurjectiveHasNoRightInverse (f : α → β) (hf : ¬ Function.Surjective f) :
    ¬ ∃ g : β → α, Function.RightInverse g f := fun ⟨_, h⟩ => hf h.surjective
abbrev NonsurjectiveHasNoRightInverse := @nonsurjectiveHasNoRightInverse

theorem injectiveRangeInverse (f : α → β) (hf : Function.Injective f) :
    Nonempty (α ≃ Set.range f) := ⟨Equiv.ofInjective f hf⟩
abbrev InjectiveRangeInverse := @injectiveRangeInverse

theorem fiberEmptyOutsideRange (f : α → β) (b : β) :
    f ⁻¹' {b} = ∅ ↔ b ∉ Set.range f := Set.preimage_singleton_eq_empty
abbrev FiberEmptyOutsideRange := @fiberEmptyOutsideRange

theorem functionNeitherInjectiveNorSurjective :
    ¬ Function.Injective (fun _ : Bool => false) ∧
      ¬ Function.Surjective (fun _ : Bool => false) := by decide
abbrev FunctionNeitherInjectiveNorSurjective := @functionNeitherInjectiveNorSurjective

end Kaplansky.SetTheoryAndMetricSpaces.Section1_4
