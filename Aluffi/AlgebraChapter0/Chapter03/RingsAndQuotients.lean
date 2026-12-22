import Mathlib.Algebra.Module.End
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
variable {R S : Type*} [Ring R] [Ring S]
namespace Aluffi.AlgebraChapter0.Chapter03

theorem lemma_3_1_2 (r : R) : 0 * r = 0 ∧ r * 0 = 0 := ⟨zero_mul r, mul_zero r⟩
abbrev AbsorbingZero := @lemma_3_1_2

theorem p143_l37 (r : R) : (-1 : R) * r = -r := neg_one_mul r
abbrev NegationByScalar := @p143_l37

theorem proposition_3_1_15 (A : Type*) [CommRing A] [Finite A] : IsDomain A ↔ IsField A :=
  ⟨fun _ => Finite.isField_of_domain A, fun h => h.isDomain⟩
abbrev FiniteDomainCriterion := @proposition_3_1_15

theorem exercise_3_1_1 (h : (0 : R) = 1) : Subsingleton R := by
  have vanish (x : R) : x = 0 := by calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩
abbrev TrivialRingCriterion := @exercise_3_1_1

theorem proposition_3_2_7 (A : Type*) [Ring A] : ∃ f : A →+* AddMonoid.End A,
    Function.Injective f ∧ ∀ a b, f a b = a * b := by
  refine ⟨Module.toAddMonoidEnd A A, ?_, fun _ _ => rfl⟩
  intro a b h
  have e : a * 1 = b * 1 := congrArg (fun f : AddMonoid.End A => f 1) h
  simpa only [mul_one] using e
abbrev RegularRingRepresentation := @proposition_3_2_7

theorem theorem_3_3_8 (I : Ideal R) [I.IsTwoSided] (f : R →+* S) (h : ∀ a ∈ I, f a = 0) :
    ∃! u : R ⧸ I →+* S, u.comp (Ideal.Quotient.mk I) = f := by
  have e := Ideal.Quotient.lift_comp_mk I f h
  exact ⟨Ideal.Quotient.lift I f h, e, fun _ hu => Ideal.Quotient.ringHom_ext (hu.trans e.symm)⟩
abbrev RingQuotientUniversality := @theorem_3_3_8

theorem corollary_3_3_10 (f : R →+* S) (hf : Function.Surjective f) :
    Nonempty (S ≃+* R ⧸ RingHom.ker f) := ⟨(RingHom.quotientKerEquivOfSurjective hf).symm⟩
abbrev RingImageQuotient := @corollary_3_3_10

theorem definition_3_4_9 {A : Type*} [CommRing A] (I : Ideal A) (_proper : I ≠ ⊤) :
    (I.IsPrime ↔ IsDomain (A ⧸ I)) ∧ (I.IsMaximal ↔ IsField (A ⧸ I)) :=
  ⟨(Ideal.Quotient.isDomain_iff_prime I).symm, Ideal.Quotient.maximal_ideal_iff_isField_quotient I⟩
abbrev QuotientTests := @definition_3_4_9

theorem proposition_3_4_12 {A : Type*} [CommRing A] (I : Ideal A) [Finite (A ⧸ I)] : I.IsPrime ↔ I.IsMaximal := by
  rw [← Ideal.Quotient.isDomain_iff_prime I, Ideal.Quotient.maximal_ideal_iff_isField_quotient I]
  exact proposition_3_1_15 (A ⧸ I)
abbrev FiniteQuotientPrimeMaximal := @proposition_3_4_12

theorem theorem_3_5_14 {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (N : Submodule R M) (f : M →ₗ[R] P) (h : N ≤ LinearMap.ker f) :
    ∃! u : (M ⧸ N) →ₗ[R] P, u.comp N.mkQ = f := by
  refine ⟨N.liftQ f h, N.liftQ_mkQ f h, ?_⟩
  intro u hu
  exact N.quot_hom_ext _ _ (fun x => DFunLike.congr_fun (hu.trans (N.liftQ_mkQ f h).symm) x)
abbrev ModuleQuotientUniversality := @theorem_3_5_14

theorem corollary_3_5_16 {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] P) (hf : Function.Surjective f) :
    Nonempty (P ≃ₗ[R] (M ⧸ LinearMap.ker f)) := ⟨(f.quotKerEquivOfSurjective hf).symm⟩
abbrev ModuleImageQuotient := @corollary_3_5_16

theorem proposition_3_6_7 {M : Type*} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N) :=
  isNoetherian_iff_submodule_quotient N
abbrev NoetherianExtension := @proposition_3_6_7

theorem corollary_3_6_8 (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] [IsNoetherianRing A]
    [Module.Finite A M] : IsNoetherian A M := inferInstance
abbrev NoetherianFiniteModule := @corollary_3_6_8

end Aluffi.AlgebraChapter0.Chapter03
