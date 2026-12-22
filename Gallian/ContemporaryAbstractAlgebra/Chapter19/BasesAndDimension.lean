import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Matrix.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter19
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

abbrev p360_l13 (K W : Type*) [Field K] [AddCommGroup W] := Module K W
abbrev VectorSpace := @p360_l13

theorem example_19_1 (n : ℕ) : Nonempty (Module ℝ (Fin n → ℝ)) := ⟨inferInstance⟩
abbrev RealCoordinateSpace := @example_19_1

theorem example_19_2 : Nonempty (Module ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := ⟨inferInstance⟩
abbrev RationalMatrixSpace := @example_19_2

theorem example_19_3 (q : ℕ) [Fact q.Prime] : Nonempty (Module (ZMod q) (Polynomial (ZMod q))) :=
  ⟨inferInstance⟩
abbrev PrimeFieldPolynomialSpace := @example_19_3

theorem example_19_4 : Nonempty (Module ℝ ℂ) := ⟨inferInstance⟩
abbrev ComplexVectorSpace := @example_19_4

theorem example_19_5 (K E : Type*) [Field K] [Field E] [Algebra K E] : Nonempty (Module K E) :=
  ⟨inferInstance⟩
abbrev FieldAsVectorSpace := @example_19_5

abbrev p361_l23 (K W : Type*) [Field K] [AddCommGroup W] [Module K W] := Submodule K W
abbrev Subspace := @p361_l23

abbrev example_19_7 (K : Type*) [Field K] [Module K V] {n : ℕ} (v : Fin n → V) :=
  Submodule.span K (Set.range v)
abbrev SpannedSubspace := @example_19_7

abbrev p362_l12 (K : Type*) [Field K] [Module K V] (s : Set V) := LinearIndepOn K id s
abbrev IndependentSet := @p362_l12

abbrev p362_l13 (K : Type*) [Field K] [Module K V] (s : Set V) := ¬ LinearIndepOn K id s
abbrev DependentSet := @p362_l13

abbrev p362_l25 (ι K W : Type*) [Field K] [AddCommGroup W] [Module K W] := Module.Basis ι K W
abbrev IndexedBasis := @p362_l25

theorem theorem_19_1 {m n : ℕ} (u : Module.Basis (Fin m) F V) (w : Module.Basis (Fin n) F V) : m = n := by
  simpa using (Module.finrank_eq_card_basis u).symm.trans (Module.finrank_eq_card_basis w)
abbrev BasisSizeInvariant := @theorem_19_1

abbrev p364_l03 (K W : Type*) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] :=
  Module.finrank K W
abbrev FiniteDimension := @p364_l03

theorem exercise_19_2 (s : Set V) (hne : s.Nonempty) (ha : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (hm : ∀ a : F, ∀ x ∈ s, a • x ∈ s) : ∃ U : Submodule F V, (U : Set V) = s := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨{ carrier := s
           zero_mem' := by simpa using hm 0 x hx
           add_mem' := fun hu hv => ha _ hu _ hv
           smul_mem' := fun a u hu => hm a u hu }, rfl⟩
abbrev SubspaceCriterion := @exercise_19_2

theorem exercise_19_20 [FiniteDimensional F V] (U : Submodule F V) (h : U ≠ ⊤) :
    Module.finrank F U < Module.finrank F V := Submodule.finrank_lt h
abbrev ProperSubspaceSmaller := @exercise_19_20

theorem exercise_19_22 (q : ℕ) [Fact q.Prime] [Module (ZMod q) V] [FiniteDimensional (ZMod q) V]
    {n : ℕ} (h : Module.finrank (ZMod q) V = n) : Nat.card V = q ^ n := by
  let b := Module.finBasisOfFinrankEq (ZMod q) V h
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
abbrev PrimeFieldSpaceSize := @exercise_19_22

theorem exercise_19_31 [FiniteDimensional F V] {n : ℕ} (h : Module.finrank F V = n) :
    Nonempty (V ≃ₗ[F] (Fin n → F)) := ⟨(Module.finBasisOfFinrankEq F V h).equivFun⟩
abbrev CoordinatesIdentifyFiniteSpace := @exercise_19_31

end Gallian.ContemporaryAbstractAlgebra.Chapter19
