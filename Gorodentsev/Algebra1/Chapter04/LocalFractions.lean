import Mathlib.RingTheory.Localization.Defs
import Mathlib.NumberTheory.Bernoulli

noncomputable section
namespace Gorodentsev.Algebra1.Chapter04

abbrev p090_l19 {R : Type*} [CommRing R] (S : Submonoid R) := Localization S
abbrev LocalizedRing := @p090_l19

theorem lemma_4_1 {R : Type*} [CommRing R] (S : Submonoid R) (a b : R) (r t : S) :
    IsLocalization.mk' (Localization S) a r = IsLocalization.mk' (Localization S) b t ↔
      ∃ s : S, (s : R) * ((t : R) * a) = (s : R) * ((r : R) * b) := IsLocalization.eq
abbrev EqualityOfFractions := @lemma_4_1

theorem lemma_4_2 {R : Type*} [CommRing R] (S : Submonoid R) (a b : R) (r s : S) :
    let f := IsLocalization.mk' (Localization S) (M := S)
    f (a * s + b * r) (r * s) = f a r + f b s ∧ f (a * b) (r * s) = f a r * f b s ∧
      f 1 1 = 1 ∧ f 0 1 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsLocalization.mk'_add]
  · rw [IsLocalization.mk'_mul]
  · rw [IsLocalization.mk'_one, map_one]
  · rw [IsLocalization.mk'_zero]
abbrev FractionArithmetic := @lemma_4_2

theorem p109_l05 : bernoulli 1 = -1 / 2 ∧ bernoulli' 1 = 1 / 2 := ⟨bernoulli_one, bernoulli'_one⟩
abbrev FirstBernoulliNumber := @p109_l05

theorem p109_l06 {n : ℕ} (h : Odd n) (hn : 1 < n) : bernoulli n = 0 := bernoulli_eq_zero_of_odd h hn
abbrev OddBernoulliNumbers := @p109_l06

theorem p109_l04 {n : ℕ} (h : n ≠ 1) : bernoulli n = bernoulli' n := bernoulli_eq_bernoulli'_of_ne_one h
abbrev OtherBernoulliNumbers := @p109_l04

end Gorodentsev.Algebra1.Chapter04
