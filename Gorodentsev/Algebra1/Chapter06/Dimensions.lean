import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

noncomputable section
open Module
namespace Gorodentsev.Algebra1.Chapter06

abbrev definition_6_1 (K V : Type*) [Field K] [AddCommGroup V] := Module K V
abbrev VectorSpace := @definition_6_1

theorem p141_l16 {R V : Type*} [Zero R] [Zero V] [SMulWithZero R V] (a : R) (v : V) :
    (0 : R) • v = 0 ∧ a • (0 : V) = 0 := ⟨zero_smul R v, smul_zero a⟩
abbrev ZeroScalarLaws := @p141_l16

theorem p141_l17 {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (v : V) :
    (-1 : R) • v = -v := neg_one_smul R v
abbrev NegativeUnitAction := @p141_l17

abbrev definition_6_3 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := Module.rank K V
abbrev VectorDimension := @definition_6_3

theorem corollary_6_3 (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Nat.card V = Nat.card K ^ finrank K V := Module.natCard_eq_pow_finrank
abbrev CountVectors := @corollary_6_3

theorem corollary_6_4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) : (Function.Bijective f ↔ LinearMap.ker f = ⊥) ∧
    (LinearMap.ker f = ⊥ ↔ LinearMap.range f = ⊤) := by
  rw [LinearMap.ker_eq_bot, LinearMap.range_eq_top]
  exact ⟨⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩,
    LinearMap.injective_iff_surjective⟩
abbrev BijectiveEndomorphism := @corollary_6_4

theorem proposition_6_3 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V)
    [FiniteDimensional K U] [FiniteDimensional K W] :
    finrank K U + finrank K W = finrank K (U ⊓ W : Submodule K V) + finrank K (U ⊔ W : Submodule K V) :=
  (Submodule.finrank_sup_add_finrank_inf_eq U W).symm.trans (Nat.add_comm _ _)
abbrev DimensionOfSum := @proposition_6_3

theorem exercise_6_22 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U : Submodule K V) :
    Equivalence (fun x y : V => x - y ∈ U) := by
  constructor
  · intro x; simpa only [sub_self] using U.zero_mem
  · intro x y h; simpa only [neg_sub] using U.neg_mem h
  · intro x y z h k; simpa only [sub_add_sub_cancel] using U.add_mem h k
abbrev SubspaceCongruence := @exercise_6_22

end Gorodentsev.Algebra1.Chapter06
