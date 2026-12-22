import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker

noncomputable section
namespace Gorodentsev.Algebra1.Chapter02

theorem lemma_2_1 {A : Type*} [AddCommGroup A] (e a b : A) (he : ∀ x, e + x = x) (hb : b + a = 0) :
    e = 0 ∧ b = -a ∧ - -a = a := by
  exact ⟨(add_zero e).symm.trans (he 0), eq_neg_of_add_eq_zero_left hb, neg_neg a⟩
abbrev AdditiveUniqueness := @lemma_2_1

theorem lemma_2_2 : (∀ (R : Type*) [NonUnitalCommRing R] (a : R), 0 * a = 0) ∧
    (∀ (R : Type*) [CommRing R] (a : R), (-1) * a = -a) :=
  ⟨fun _ _ a => zero_mul a, fun _ _ a => neg_one_mul a⟩
abbrev ZeroAndNegativeOne := @lemma_2_2

theorem p042_l23 (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y :=
  ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩
abbrev BezoutIdentity := @p042_l23

abbrev definition_2_2 {R : Type*} [CommRing R] (a b : R) := IsCoprime a b
abbrev CoprimeElements := @definition_2_2

theorem lemma_2_3 {R : Type*} [CommRing R] {a b : R} (h : IsCoprime a b) (c : R) :
    (b ∣ a * c → b ∣ c) ∧ (a ∣ c → b ∣ c → a * b ∣ c) ∧
    (∀ (n : ℕ) (f : Fin n → R), (∀ i, IsCoprime a (f i)) → IsCoprime a (∏ i, f i)) :=
  ⟨h.symm.dvd_of_dvd_mul_left, h.mul_dvd, fun _ _ hf => IsCoprime.prod_right fun i _ => hf i⟩
abbrev CoprimeDivisibility := @lemma_2_3

theorem exercise_2_9 {R : Type*} [CommRing R] {a : R} (h : IsNilpotent a) : IsUnit (1 + a) :=
  h.isUnit_one_add
abbrev NilpotentPerturbation := @exercise_2_9

theorem theorem_2_1 {p : ℕ} (hp : p.Prime) (a : ℤ) : Int.ModEq p (a ^ p) a :=
  Int.ModEq.pow_prime_eq_self hp a
abbrev FermatCongruence := @theorem_2_1

theorem exercise_2_14 {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) : ∃ h : A →+ C, ∀ a, h a = g (f a) :=
  ⟨g.comp f, fun _ => rfl⟩
abbrev ComposeHomomorphisms := @exercise_2_14

theorem lemma_2_4 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    f 0 = 0 ∧ (∀ a, f (-a) = -f a) ∧ ∃ H : AddSubgroup B, (H : Set B) = Set.range f :=
  ⟨map_zero f, map_neg f, f.range, rfl⟩
abbrev AdditiveImages := @lemma_2_4

theorem exercise_2_15 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B) :
    ∃ h : A →+ B, ∀ a, h a = f a + g a := ⟨f + g, fun _ => rfl⟩
abbrev AddHomomorphisms := @exercise_2_15

end Gorodentsev.Algebra1.Chapter02
