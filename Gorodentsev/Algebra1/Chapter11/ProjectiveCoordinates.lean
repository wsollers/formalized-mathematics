import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Gorodentsev.Algebra1.Chapter11

abbrev p269_l07 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := Projectivization K V
abbrev ProjectiveSpace := @p269_l07

theorem p269_l09 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Nonempty (Projectivization K V ≃ {U : Submodule K V // Module.finrank K U = 1}) :=
  ⟨Projectivization.equivSubmodule K V⟩
abbrev PointsAreLines := @p269_l09

theorem p270_l07 [Finite K] {n : ℕ} (h : Module.finrank K V = n + 1) :
    Nat.card (Projectivization K V) = (Nat.card V - 1) / (Nat.card K - 1) ∧
    Nat.card (Projectivization K V) = ∑ i ∈ Finset.range (n + 1), Nat.card K ^ i :=
  ⟨Projectivization.card'' K V, Projectivization.card_of_finrank K V h⟩
abbrev CountProjectivePoints := @p270_l07

theorem p270_l12 (K : Type*) [Field K] [Module K V] (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K v hv = Projectivization.mk K w hw ↔ ∃ a : Kˣ, a • w = v :=
  Projectivization.mk_eq_mk_iff K v w hv hw
abbrev HomogeneousEquality := @p270_l12

theorem p274_l20 [Infinite K] {ι : Type*} {p q : MvPolynomial ι K}
    (h : ∀ x : ι → K, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q :=
  MvPolynomial.funext h
abbrev InfiniteFieldEvaluation := @p274_l20

end Gorodentsev.Algebra1.Chapter11
