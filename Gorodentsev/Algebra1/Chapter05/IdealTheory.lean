import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial
namespace Gorodentsev.Algebra1.Chapter05

theorem exercise_5_1 {R : Type*} [CommRing R] (I : Ideal R) :
    ((∃ a ∈ I, IsUnit a) ↔ (1 : R) ∈ I) ∧ ((1 : R) ∈ I ↔ I = ⊤) := by
  refine ⟨⟨?_, fun h => ⟨1, h, isUnit_one⟩⟩, I.eq_top_iff_one.symm⟩
  rintro ⟨a, ha, hu⟩
  exact I.eq_top_iff_one.mp (I.eq_top_of_isUnit_mem ha hu)
abbrev UnitInIdeal := @exercise_5_1

abbrev definition_5_1 (R : Type*) [CommRing R] := IsNoetherianRing R
abbrev NoetherianRing := @definition_5_1

theorem theorem_5_1 (R : Type*) [CommRing R] [IsNoetherianRing R] : IsNoetherianRing R[X] := by
  apply Polynomial.isNoetherianRing
abbrev HilbertBasisTheorem := @theorem_5_1

theorem exercise_5_9 {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (R ⧸ I) :=
  isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
abbrev NoetherianQuotient := @exercise_5_9

abbrev definition_5_3 (R : Type*) [CommRing R] [IsDomain R] := IsPrincipalIdealRing R
abbrev PrincipalIdealDomain := @definition_5_3

theorem theorem_5_2 (R : Type*) [EuclideanDomain R] : IsPrincipalIdealRing R := inferInstance
abbrev EuclideanImpliesPrincipal := @theorem_5_2

theorem corollary_5_5 (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    UniqueFactorizationMonoid R := inferInstance
abbrev UniqueFactorizationInPrincipalDomains := @corollary_5_5

theorem theorem_5_3 (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid R[X] := inferInstance
abbrev UniqueFactorizationInPolynomials := @theorem_5_3

theorem exercise_5_22 : (X : ℤ[X]) ^ 4 + 4 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by
  ring
abbrev QuarticFactorization := @exercise_5_22

end Gorodentsev.Algebra1.Chapter05
