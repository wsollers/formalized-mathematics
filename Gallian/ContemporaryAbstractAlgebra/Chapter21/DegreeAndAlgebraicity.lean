import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter21
open Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

abbrev p385_l11 (K : Type*) [Field K] [Algebra K E] (x : E) := IsAlgebraic K x
abbrev AlgebraicElement := @p385_l11

abbrev p385_l14 (K : Type*) [Field K] [Algebra K E] (x : E) := Transcendental K x
abbrev TranscendentalElement := @p385_l14

abbrev p385_l15 (K L : Type*) [Field K] [Field L] [Algebra K L] := Algebra.IsAlgebraic K L
abbrev AlgebraicExtension := @p385_l15

abbrev p385_l17 (K : Type*) [Field K] [Algebra K E] (x : E) := IntermediateField.adjoin K ({x} : Set E)
abbrev SimpleExtension := @p385_l17

theorem p386_l13 (x : E) : IsAlgebraic F x ↔ ¬ Function.Injective (aeval x : F[X] →ₐ[F] E) :=
  isAlgebraic_iff_not_injective
abbrev EvaluationKernelCriterion := @p386_l13

theorem theorem_21_2 (x : E) (h : IsAlgebraic F x) :
    ∃! f : F[X], f.Monic ∧ Irreducible f ∧ aeval x f = 0 := by
  refine ⟨minpoly F x, ⟨minpoly.monic h.isIntegral, minpoly.irreducible h.isIntegral,
    minpoly.aeval F x⟩, ?_⟩
  rintro g ⟨hm, hi, hz⟩
  exact minpoly.eq_of_irreducible_of_monic hi hz hm
abbrev UniqueMonicIrreducible := @theorem_21_2

theorem theorem_21_3 (x : E) (_h : IsAlgebraic F x) (f : F[X]) (hf : aeval x f = 0) : minpoly F x ∣ f :=
  minpoly.dvd F x hf
abbrev MinimalPolynomialDivides := @theorem_21_3

abbrev p387_l02 (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :=
  Module.finrank K L
abbrev ExtensionDegree := @p387_l02

theorem p387_l10 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
abbrev ComplexDegreeOverReals := @p387_l10

theorem theorem_21_4 (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Algebra.IsAlgebraic K L := inferInstance
abbrev FiniteImpliesAlgebraic := @theorem_21_4

variable (F E) (K : Type*) [Field K] [Algebra E K] [Algebra F K] [IsScalarTower F E K]

theorem theorem_21_5 [FiniteDimensional F E] [FiniteDimensional E K] :
    FiniteDimensional F K ∧ Module.finrank F K = Module.finrank E K * Module.finrank F E :=
  ⟨FiniteDimensional.trans F E K, by rw [mul_comm, Module.finrank_mul_finrank]⟩
abbrev DegreeInATower := @theorem_21_5

theorem theorem_21_7 [Algebra.IsAlgebraic F E] [Algebra.IsAlgebraic E K] : Algebra.IsAlgebraic F K :=
  Algebra.IsAlgebraic.trans F E K
abbrev AlgebraicityInATower := @theorem_21_7

theorem p392_l07  : ∃ A : IntermediateField F E, ∀ x : E, x ∈ A ↔ IsAlgebraic F x :=
  ⟨algebraicClosure F E, fun _ => mem_algebraicClosure_iff⟩
abbrev SubfieldOfAlgebraicElements := @p392_l07

theorem exercise_21_1 (x : E) (h : IsAlgebraic F x) :
    (∃! f : F[X], f.Monic ∧ Irreducible f ∧ aeval x f = 0) ∧
    ∀ f : F[X], aeval x f = 0 → minpoly F x ∣ f :=
  ⟨theorem_21_2 x h, theorem_21_3 x h⟩
abbrev MinimalPolynomialCharacterization := @exercise_21_1

end Gallian.ContemporaryAbstractAlgebra.Chapter21
