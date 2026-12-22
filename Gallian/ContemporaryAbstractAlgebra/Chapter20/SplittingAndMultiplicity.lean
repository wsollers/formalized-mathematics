import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter20
open Polynomial
variable {F : Type*} [Field F]

abbrev p369_l14 (K E : Type*) [Field K] [Field E] := Algebra K E
abbrev ExtensionField := @p369_l14

theorem theorem_20_1 (f : F[X]) (h : 0 < f.degree) : ∃ x : AlgebraicClosure F, aeval x f = 0 :=
  IsAlgClosed.exists_aeval_eq_zero _ f h.ne'
abbrev RootInAnExtension := @theorem_20_1

abbrev p371_l21 (E : Type*) [Field E] [Algebra F E] (f : F[X]) := (f.map (algebraMap F E)).Splits
abbrev SplitsOver := @p371_l21

abbrev p371_l24 (E : Type*) [Field E] [Algebra F E] (f : F[X]) := IsSplittingField F E f
abbrev SplittingExtension := @p371_l24

theorem theorem_20_2 (f : F[X]) (_h : 0 < f.degree) : IsSplittingField F f.SplittingField f := inferInstance
abbrev SplittingFieldExists := @theorem_20_2

theorem p377_l03 (E K : Type*) [Field E] [Field K] [Algebra F E] [Algebra F K]
    (f : F[X]) [IsSplittingField F E f] [IsSplittingField F K f] : Nonempty (E ≃ₐ[F] K) :=
  ⟨(IsSplittingField.algEquiv E f).trans (IsSplittingField.algEquiv K f).symm⟩
abbrev SplittingFieldUnique := @p377_l03

abbrev p377_l26 (f : F[X]) := derivative f
abbrev FormalDerivative := @p377_l26

theorem p377_l33 (f g : F[X]) (a : F) :
    derivative (f + g) = derivative f + derivative g ∧
    derivative (C a * f) = C a * derivative f ∧
    derivative (f * g) = f * derivative g + g * derivative f :=
  ⟨derivative_add, derivative_C_mul a f, by rw [derivative_mul, mul_comm (derivative f), add_comm]⟩
abbrev FormalDerivativeLaws := @p377_l33

theorem p378_l35 [CharZero F] (f : F[X]) (h : Irreducible f) : f.Separable := h.separable
abbrev IrreducibleInCharacteristicZero := @p378_l35

abbrev p379_l17 (K : Type*) [Field K] := PerfectField K
abbrev PerfectFieldStructure := @p379_l17

theorem theorem_20_7 (K : Type*) [Field K] [Finite K] : PerfectField K := inferInstance
abbrev FiniteFieldPerfect := @theorem_20_7

theorem theorem_20_8 [PerfectField F] (f : F[X]) (h : Irreducible f) : f.Separable :=
  PerfectField.separable_of_irreducible h
abbrev PerfectFieldSeparability := @theorem_20_8

end Gallian.ContemporaryAbstractAlgebra.Chapter20
