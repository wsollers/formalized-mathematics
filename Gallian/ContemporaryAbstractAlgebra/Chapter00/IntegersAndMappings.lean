import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Logic.Function.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter00

theorem p018_l27 (S : Set ℕ) (h : S.Nonempty) : ∃ n, IsLeast S n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hx => Nat.find_min' h hx⟩
abbrev PositiveIntegersHaveLeastElement := @p018_l27

def p018_l14 (t s : ℤ) : Prop := t ≠ 0 ∧ t ∣ s
abbrev NonzeroDivisorOfInteger := @p018_l14

abbrev p018_l16 (p : ℕ) := Nat.Prime p
abbrev PositivePrime := @p018_l16

abbrev p018_l18 (s t : ℤ) := t ∣ s
abbrev IntegerMultiple := @p018_l18

theorem theorem_0_1 (a b : ℤ) (hb : 0 < b) :
    ∃! qr : ℤ × ℤ, a = b * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < b := by
  refine ⟨(a / b, a % b), ?_, ?_⟩
  · exact ⟨(Int.mul_ediv_add_emod a b).symm, Int.emod_nonneg a hb.ne', Int.emod_lt_of_pos a hb⟩
  · rintro ⟨q, r⟩ ⟨he, h₀, h₁⟩
    have h : a / b = q ∧ a % b = r := (Int.ediv_emod_unique'' hb.ne').2
      ⟨(add_comm r (b * q)).trans he.symm, h₀, by rw [abs_of_pos hb]; exact h₁⟩
    exact Prod.ext h.1.symm h.2.symm
abbrev UniqueQuotientAndRemainder := @theorem_0_1

theorem example_0_1 : (17 : ℤ) / 5 = 3 ∧ (17 : ℤ) % 5 = 2 ∧
    (-23 : ℤ) / 6 = -4 ∧ (-23 : ℤ) % 6 = 1 := by decide
abbrev SignedDivisionExamples := @example_0_1

abbrev p020_l06 (a b : ℤ) := Int.gcd a b
abbrev IntegerGcd := @p020_l06

def p020_l10 (a b : ℤ) : Prop := Int.gcd a b = 1
abbrev RelativelyPrime := @p020_l10

theorem theorem_0_2 (a b : ℤ) (ha : a ≠ 0) (_hb : b ≠ 0) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ x y : ℤ, (n : ℤ) = a * x + b * y} (a.gcd b) :=
  Int.gcd_least_linear ha
abbrev LeastPositiveCombination := @theorem_0_2

theorem p020_l31 (a b : ℤ) (h : Int.gcd a b = 1) : ∃ s t : ℤ, a * s + b * t = 1 := by
  refine ⟨a.gcdA b, a.gcdB b, ?_⟩
  rw [← Int.gcd_eq_gcd_ab, h, Int.natCast_one]
abbrev CoprimeCombination := @p020_l31

theorem example_0_2 : Nat.gcd 4 15 = 1 ∧ Nat.gcd 4 10 = 2 ∧
    Nat.gcd (2^2 * 3^2 * 5) (2 * 3^3 * 7^2) = 2 * 3^2 ∧
    4 * 4 + 15 * (-1 : ℤ) = 1 ∧ 4 * (-2 : ℤ) + 10 * 1 = 2 := by decide
abbrev GcdAndCombinationExamples := @example_0_2

theorem p021_l31 (p a b : ℤ) (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  hp.dvd_or_dvd h
abbrev PrimeDividesProduct := @p021_l31

theorem p021_l10 : (6 : ℤ) ∣ 4 * 3 ∧ ¬ (6 : ℤ) ∣ 4 ∧ ¬ (6 : ℤ) ∣ 3 := by decide
abbrev CompositeFailsEuclid := @p021_l10

theorem theorem_0_3 (n : ℕ) (hn : 1 < n) :
    ∃ l : List ℕ, l ≠ [] ∧ l.prod = n ∧ (∀ p ∈ l, Nat.Prime p) ∧
      ∀ m : List ℕ, m.prod = n → (∀ p ∈ m, Nat.Prime p) → List.Perm m l :=
  ⟨n.primeFactorsList, (Nat.primeFactorsList_ne_nil n).mpr hn,
    Nat.prod_primeFactorsList (by omega), fun _ h => Nat.prime_of_mem_primeFactorsList h,
    fun _ hm hp => Nat.primeFactorsList_unique hm hp⟩
abbrev PrimeFactorizationUpToPermutation := @theorem_0_3

abbrev p021_l20 (a b : ℤ) := Int.lcm a b
abbrev IntegerLcm := @p021_l20

theorem example_0_3 : Nat.lcm 4 6 = 12 ∧ Nat.lcm 4 8 = 8 ∧ Nat.lcm 10 12 = 60 ∧
    Nat.lcm 6 5 = 30 ∧ Nat.lcm (2^2 * 3^2 * 5) (2 * 3^3 * 7^2) =
      2^2 * 3^3 * 5 * 7^2 := by decide
abbrev LcmExamples := @example_0_3

theorem p022_l09 : 25 % 12 = 1 ∧ 23 % 7 = 2 ∧ 26 % 12 = 2 := by decide
abbrev CalendarOffsets := @p022_l09

abbrev p022_l21 (a n : ℤ) := a % n
abbrev IntegerRemainder := @p022_l21

theorem p022_l23 : 3 % 2 = 1 ∧ 6 % 2 = 0 ∧ 11 % 3 = 2 ∧ 62 % 85 = 62 ∧
    (-2 : ℤ) % 15 = 13 := by decide
abbrev SignedRemainders := @p022_l23

theorem p022_l28 (a b n : ℤ) (_hn : 0 < n) : a % n = b % n ↔ n ∣ a - b := by
  rw [eq_comm]
  exact Int.modEq_iff_dvd
abbrev RemainderCriterion := @p022_l28

theorem p022_l33 : (27 * 36) % 11 = 4 ∧ (5 * 3) % 11 = 4 := by decide
abbrev ReduceBeforeMultiplying := @p022_l33

theorem example_0_4 : 3953988164 % 9 = 2 ∧ 3955988164 % 9 = 4 := by decide
abbrev PostalCheckResidues := @example_0_4

theorem theorem_0_4 (S : Set ℤ) (a : ℤ) (ha : a ∈ S)
    (h : ∀ n : ℤ, a ≤ n → n ∈ S → n + 1 ∈ S) : ∀ n : ℤ, a ≤ n → n ∈ S :=
  Int.leInduction (m := a) (motive := fun n _ => n ∈ S) ha h
abbrev IntegerInduction := @theorem_0_4

theorem theorem_0_5 (S : Set ℤ) (a : ℤ) (ha : a ∈ S)
    (step : ∀ n : ℤ, a < n → (∀ k, a ≤ k → k < n → k ∈ S) → n ∈ S)
    (n : ℤ) (hn : a ≤ n) : n ∈ S := by
  have h : ∀ m : ℤ, a ≤ m → ∀ k : ℤ, a ≤ k → k ≤ m → k ∈ S := by
    refine Int.leInduction (m := a) (motive := fun m _ => ∀ k : ℤ, a ≤ k → k ≤ m → k ∈ S) ?_ ?_
    · intro k hk hka
      exact (le_antisymm hk hka) ▸ ha
    · intro m hm ih k hk hkm
      by_cases hle : k ≤ m
      · exact ih k hk hle
      · exact step k (by omega) fun i hi hik => ih i hi (by omega)
  exact h n hn n hn le_rfl
abbrev StrongIntegerInduction := @theorem_0_5

abbrev p031_l09 {A : Type*} (r : A → A → Prop) := Equivalence r
abbrev EquivalenceRelation := @p031_l09

def p031_l23 {A : Type*} (r : A → A → Prop) (a : A) : Set A := {x | r x a}
abbrev EquivalenceClass := @p031_l23

theorem example_0_12 (n : ℤ) (_hn : 0 < n) : Equivalence (Int.ModEq n) ∧
    ∀ a x : ℤ, Int.ModEq n x a ↔ ∃ k, x = a + n * k := by
  refine ⟨⟨fun _ => rfl, fun h => Eq.symm h, fun h g => Eq.trans h g⟩, ?_⟩
  intro a x
  exact Int.modEq_comm.trans Int.modEq_iff_add_fac
abbrev CongruenceClasses := @example_0_12

abbrev p033_l20 (A B : Type*) := A → B
abbrev Mapping := @p033_l20

abbrev p034_l07 {A B C : Type*} (g : B → C) (f : A → B) := g ∘ f
abbrev Composition := @p034_l07

abbrev p034_l17 {A B : Type*} (f : A → B) := Function.Injective f
abbrev OneToOne := @p034_l17

abbrev p035_l01 {A B : Type*} (f : A → B) := Function.Surjective f
abbrev Onto := @p035_l01

theorem theorem_0_7 {A B C D : Type*} (f : A → B) (g : B → C) (k : C → D) :
    k ∘ (g ∘ f) = (k ∘ g) ∘ f ∧
    (Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)) ∧
    (Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f)) ∧
    (Function.Bijective f → ∃ h : B → A, Function.Surjective h ∧
      Function.LeftInverse h f ∧ Function.RightInverse h f) := by
  refine ⟨rfl, fun hf hg => hg.comp hf, fun hf hg => hg.comp hf, ?_⟩
  intro hf
  obtain ⟨h, hl, hr⟩ := Function.bijective_iff_has_inverse.mp hf
  exact ⟨h, fun a => ⟨f a, hl a⟩, hl, hr⟩
abbrev CompositionLawsAndInverse := @theorem_0_7

theorem exercise_0_2 : Nat.gcd (2^4 * 3^2 * 5 * 7^2) (2 * 3^3 * 7 * 11) = 126 ∧
    Nat.lcm (2^3 * 3^2 * 5) (2 * 3^3 * 7 * 11) = 83160 := by decide
abbrev FactorPowerGcdAndLcm := @exercise_0_2

theorem exercise_0_3 : 51 % 13 = 12 ∧ 342 % 85 = 2 ∧ 62 % 15 = 2 ∧ 10 % 15 = 10 ∧
    (82 * 73) % 7 = 1 ∧ (51 + 68) % 7 = 0 ∧ (35 * 24) % 11 = 4 ∧
    (47 + 68) % 11 = 5 := by decide
abbrev EightRemainders := @exercise_0_3

theorem exercise_0_4 : ∃ s t u v : ℤ, 7*s + 11*t = 1 ∧ 7*u + 11*v = 1 ∧ s ≠ u :=
  ⟨-3, 2, 8, -5, by decide⟩
abbrev DistinctBezoutWitnesses := @exercise_0_4

theorem exercise_0_7 (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) :
    a * b = Nat.lcm a b * Nat.gcd a b := by
  rw [Nat.mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]
abbrev ProductOfGcdAndLcm := @exercise_0_7

theorem exercise_0_9 (a b n : ℤ) (hn : 0 < n) : a % n = b % n ↔ n ∣ a - b :=
  p022_l28 a b n hn
abbrev CongruenceByDivisibility := @exercise_0_9

theorem exercise_0_11 (n a b x y : ℤ) (_hn : 1 < n) (hx : a % n = x) (hy : b % n = y) :
    (a + b) % n = (x + y) % n ∧ (a * b) % n = (x * y) % n := by
  subst x
  subst y
  exact ⟨Int.add_emod a b n, Int.mul_emod a b n⟩
abbrev ReduceOperands := @exercise_0_11

theorem exercise_0_21 (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p := Nat.exists_infinite_primes n
abbrev UnboundedPrimes := @exercise_0_21

theorem exercise_0_33 : (2 + 3736) % 24 = 18 := by decide
abbrev ClockAfterElapsedHours := @exercise_0_33

theorem exercise_0_57 {A B C : Type*} (f g : B → C) (h : A → B)
    (hh : Function.Bijective h) (he : f ∘ h = g ∘ h) : f = g :=
  hh.2.injective_comp_right he
abbrev CancelBijectivePrecomposition := @exercise_0_57

end Gallian.ContemporaryAbstractAlgebra.Chapter00
