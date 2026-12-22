import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter29
open MulAction
variable {G X : Type*} [Group G] [MulAction G X]

abbrev p504_l13 (Y : Type*) [MulAction G Y] (g : G) := fixedBy Y g
abbrev FixedPointsOfElement := @p504_l13

theorem theorem_29_1 (A Y : Type*) [Group A] [MulAction A Y] [Fintype A] [Fintype Y]
    [∀ g : A, Fintype (fixedBy Y g)] [Fintype (Quotient (orbitRel A Y))] :
    Fintype.card (Quotient (orbitRel A Y)) = (∑ g : A, Fintype.card (fixedBy Y g)) / Fintype.card A := by
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Nat.mul_div_cancel _ Fintype.card_pos]
abbrev BurnsideOrbitCount := @theorem_29_1

theorem p505_l32 : (20 + 0 + 2 + 0 + 2 + 0) / 6 = 4 := by decide
abbrev HexagonalTileAverage := @p505_l32

theorem p506_l05 : (20 + 2 * 2 + 3 * 4) / 12 = 3 := by decide
abbrev NecklaceAverage := @p506_l05

theorem p506_l10 : Fintype.card (Fin 6 → Fin 3) = 729 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide
abbrev UnrestrictedEdgeColorings := @p506_l10

theorem p508_l03 : (3 ^ 6 + 8 * 3 ^ 2 + 3 * 3 ^ 4) / 12 = 87 := by decide
abbrev TetrahedralAverage := @p508_l03

abbrev p508_l37 (A Y : Type*) [Group A] := A →* Equiv.Perm Y
abbrev ActionHomomorphism := @p508_l37

theorem p509_l03 (A : Type*) [Group A] [MulAction A X] (x y : X) :
    y ∈ orbit A x ↔ ∃ g : A, g • x = y := Iff.rfl
abbrev EquivalentObjects := @p509_l03

theorem p509_l05 (φ : G →* Equiv.Perm X) (h : ¬ Function.Injective φ) :
    ∃ g k : G, g ≠ k ∧ ∀ x, φ g x = φ k x := by
  by_contra hn
  apply h
  intro g k he
  by_contra hne
  exact hn ⟨g, k, hne, fun x => by rw [he]⟩
abbrev NonfaithfulAction := @p509_l05

theorem exercise_29_14 (H : Subgroup G) : ∃ φ : G →* Equiv.Perm (G ⧸ H),
    ∀ g x : G, φ g (x : G ⧸ H) = ((g * x : G) : G ⧸ H) :=
  ⟨MulAction.toPermHom G (G ⧸ H), fun _ _ => rfl⟩
abbrev LeftCosetAction := @exercise_29_14

end Gallian.ContemporaryAbstractAlgebra.Chapter29
