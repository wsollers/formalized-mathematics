import Zorich.MathematicalAnalysis2.Chapter10.GroupingNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open ArgumentSplit

universe u
namespace IteratedTransformations

-- Each successive target carries its own norm and scalar action.
structure Target (K : Type*) [RCLike K] where
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace K carrier]

attribute [scoped instance] Target.group Target.space

variable {K : Type*} [RCLike K]

-- As in PDF 74:12–13 the one-input space represents the continuous
-- linear maps. Keep the one-tuple notation to apply Proposition 4 directly.
def oneInput (X : Fin 1 → Type u) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    (Y : Target.{u} K) : Target.{u} K where
  carrier := p074_l22 K X Y.carrier

-- Starting on the right, form ℒ(Xₙ; Y), then ℒ(Xₙ₋₁; ℒ(Xₙ; Y)), and so on.
def nested : {n : ℕ} → (X : Fin (n + 1) → Type u) →
    [∀ i, NormedAddCommGroup (X i)] → [∀ i, NormedSpace K (X i)] →
    Target.{u} K → Target.{u} K
  | 0, X, _, _, Y => oneInput X Y
  | _ + 1, X, _, _, Y => nested (First X) (oneInput (Last X) Y)

-- PDF 76:63–66. At each step separate the last input. The induction
-- hypothesis handles the preceding inputs with this new target.
def flatten : {n : ℕ} → (X : Fin (n + 1) → Type u) →
    [∀ i, NormedAddCommGroup (X i)] → [∀ i, NormedSpace K (X i)] →
    (Y : Target.{u} K) → (nested X Y).carrier ≃ₗᵢ[K] p074_l22 K X Y.carrier
  | 0, X, _, _, Y => LinearIsometryEquiv.refl K (p074_l22 K X Y.carrier)
  | _ + 1, X, _, _, Y =>
    (flatten (First X) (oneInput (Last X) Y)).trans (proposition_10_2_4 X)

end IteratedTransformations

open IteratedTransformations

def p076_l63 (K : Type*) [RCLike K] {n : ℕ} (X : Fin (n + 1) → Type u) (Y : Type u)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    [NormedAddCommGroup Y] [NormedSpace K Y] :
    (nested X ({ carrier := Y } : Target K)).carrier ≃ₗᵢ[K] p074_l22 K X Y :=
  flatten X { carrier := Y }

abbrev NestedLinearTransformationIsometry := @p076_l63

end
end Zorich.MathematicalAnalysis2.Chapter10
