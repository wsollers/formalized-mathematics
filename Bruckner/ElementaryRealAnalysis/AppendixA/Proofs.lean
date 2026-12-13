import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Appendix A.5–A.7: contradiction, contraposition and counterexamples. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

theorem p979_l17 (P : Prop) : (P ∨ ¬ P) ∧ ¬ (P ∧ ¬ P) := by
  exact ⟨Classical.em P, fun h => h.2 h.1⟩

abbrev ExclusiveAlternatives := p979_l17

theorem p979_l26 (P : Prop) (h : ¬ P → False) : P := by
  exact Classical.byContradiction h

abbrev IndirectProof := p979_l26

theorem p979_l31 (x : ℝ) (hx : 0 < x) : 0 < 1 / x := by
  apply p979_l26
  intro h
  have hle := mul_le_mul_of_nonneg_left (le_of_not_gt h) hx.le
  rw [one_div, mul_inv_cancel₀ hx.ne', mul_zero] at hle
  exact not_le_of_gt zero_lt_one hle

abbrev PositiveReciprocalByContradiction := p979_l31

theorem p980_l24 (P : Prop) : ¬ ¬ P ↔ P := by
  exact not_not

abbrev ClassicalDoubleNegation := p980_l24

theorem note_389 (m n : ℕ) (h : m ^ 2 = 2 * n ^ 2) : 2 ∣ m ∧ 2 ∣ n := by
  have hm : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m ^ 2 from ⟨_, h⟩)
  refine ⟨hm, ?_⟩
  obtain ⟨k, rfl⟩ := hm
  have hn : n ^ 2 = 2 * k ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← h]
    ring
  exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ n ^ 2 from ⟨_, hn⟩)

abbrev SquareTwiceSquareForcesEvenPair := note_389

theorem exercise_A_5_1 : Irrational (Real.sqrt 2) := by
  apply p979_l26
  intro h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  rw [Rat.cast_def] at hq
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hs : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 := by
    rw [← (eq_div_iff hd).mp hq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hi : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hs
  have hn : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hi
  obtain ⟨hm, hn'⟩ := note_389 _ _ hn
  have hdiv := Nat.dvd_gcd hm hn'
  rw [q.reduced.gcd_eq_one] at hdiv
  exact Nat.prime_two.not_dvd_one hdiv

abbrev IrrationalSquareRootOfTwoByParity := exercise_A_5_1

theorem note_390_factorization (n : ℕ) (hn : 0 < n) :
    ∃ L : List ℕ, (∀ p ∈ L, Nat.Prime p) ∧ L.prod = n := by
  exact ⟨n.primeFactorsList, fun _ hp => Nat.prime_of_mem_primeFactorsList hp,
    Nat.prod_primeFactorsList hn.ne'⟩

abbrev PositiveIntegerPrimeProduct := note_390_factorization

theorem note_390 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ p, Nat.Prime p ∧ p ∣ (∏ q ∈ S, q) + 1 ∧ p ∉ S := by
  have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).pos
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show (∏ q ∈ S, q) + 1 ≠ 1 by omega)
  refine ⟨p, hp, hd, ?_⟩
  intro h
  have hprod : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) h
  exact hp.not_dvd_one ((Nat.dvd_add_right hprod).mp hd)

abbrev PrimeOutsideFiniteList := note_390

theorem exercise_A_5_2 : {p : ℕ | Nat.Prime p}.Infinite := by
  intro h
  obtain ⟨p, hp, _, hout⟩ := note_390 h.toFinset (fun _ hq => h.mem_toFinset.mp hq)
  exact hout (h.mem_toFinset.mpr hp)

abbrev InfinitelyManyPrimesByContradiction := exercise_A_5_2

theorem p981_l10 (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  exact not_imp_not.symm

abbrev ContrapositionEquivalence := p981_l10

section UnitInterval

open BoxIntegral

-- One coordinate gives the ordinary tagged Riemann sums on the unit interval.
local notation "unitIntervalBox" => (Box.mk 0 1 (fun _ => zero_lt_one) : Box (Fin 1))

theorem p981_l29 (f : ℝ → ℝ) (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0) :
    integral unitIntervalBox IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume = 0 := by
  have heq : Set.EqOn (fun x : Fin 1 → ℝ => f (x 0)) (fun _ => 0)
      (Box.Icc unitIntervalBox) := by
    intro x hx
    change (0 : Fin 1 → ℝ) ≤ x ∧ x ≤ (1 : Fin 1 → ℝ) at hx
    exact hz (x 0) ⟨hx.1 0, hx.2 0⟩
  have h : HasIntegral unitIntervalBox IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume 0 := by
    exact (hasIntegral_congr unitIntervalBox IntegrationParams.Riemann
      (vol₁ := BoxAdditiveMap.volume) (vol₂ := BoxAdditiveMap.volume) heq (fun _ _ => rfl) 0).mpr
      hasIntegral_zero
  exact h.integral_eq

abbrev RiemannIntegralOfVanishingFunction := p981_l29

theorem p981_l21 (f : ℝ → ℝ)
    (h : integral unitIntervalBox IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0 := by
  by_contra hn
  apply h
  exact p981_l29 f (fun x hx => not_not.mp (fun hne => hn ⟨x, hx, hne⟩))

abbrev NonzeroRiemannIntegralHasNonzeroValue := p981_l21

end UnitInterval

theorem note_391 (x : ℝ) (h : ∃ r q : ℚ, x + r = q) : ∃ s : ℚ, x = s := by
  obtain ⟨r, q, hq⟩ := h
  exact ⟨q - r, by rw [Rat.cast_sub, ← hq, add_sub_cancel_right]⟩

abbrev RationalTranslateRecoversRational := note_391

theorem exercise_A_6_1 (x : ℝ) : Irrational x → ∀ r : ℚ, Irrational (x + r) := by
  refine (p981_l10 _ _).mpr ?_
  intro h
  obtain ⟨r, hr⟩ := not_forall.mp h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hr
  obtain ⟨s, hs⟩ := note_391 x ⟨r, q, hq⟩
  exact fun hx => hx ⟨s, hs.symm⟩

abbrev IrrationalPlusRationalByContraposition := exercise_A_6_1

def p982_l10 (n : ℕ) : ℕ := n ^ 2 + n + 17

abbrev PrimeCandidatePolynomial := p982_l10

theorem p982_l12 :
    p982_l10 1 = 19 ∧ p982_l10 2 = 23 ∧ p982_l10 3 = 29 ∧ p982_l10 4 = 37 ∧
    Nat.Prime (p982_l10 1) ∧ Nat.Prime (p982_l10 2) ∧
    Nat.Prime (p982_l10 3) ∧ Nat.Prime (p982_l10 4) := by
  norm_num [p982_l10]

abbrev FirstFourPrimeValues := p982_l12

theorem p982_l19 (k : ℕ) (hk : 0 < k) : ¬ Nat.Prime (p982_l10 (17 * k)) := by
  have h : p982_l10 (17 * k) = 17 * (17 * k ^ 2 + k + 1) := by
    unfold p982_l10
    ring
  rw [h]
  exact Nat.not_prime_mul (by decide) (by omega)

abbrev CompositeAtPositiveMultiplesOfSeventeen := p982_l19

theorem p982_l20 :
    p982_l10 17 = 17 * 19 ∧ ¬ (∀ n : ℕ, 0 < n → Nat.Prime (p982_l10 n)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact p982_l19 1 (by decide) (h (17 * 1) (by decide))

abbrev SeventeenRefutesPrimeConjecture := p982_l20

theorem p982_l29 (P Q : Prop) : ¬ (Q → P) ↔ Q ∧ ¬ P := by
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun hn => h fun hq => (hn hq).elim,
      fun hp => h fun _ => hp⟩
  · exact fun h hconv => h.2 (hconv h.1)

abbrev CounterexampleToConverse := p982_l29

theorem p983_l6 (f : ℝ → ℝ) (h : Differentiable ℝ f) : Continuous f := by
  exact h.continuous

abbrev DifferentiabilityImpliesContinuity := p983_l6

theorem p983_l12 : Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  exact ⟨continuous_abs, not_differentiableAt_abs_zero⟩

abbrev ContinuousCornerAtZero := p983_l12

theorem exercise_A_7_1 : ∃ n : ℕ, 0 < n ∧ ∃ x : ℚ, 4 * x ^ 2 + x - n = 0 := by
  exact ⟨5, by decide, 1, by norm_num⟩

abbrev RationalRootForPositiveParameter := exercise_A_7_1

theorem exercise_A_7_2 :
    (∀ p : ℕ, Nat.Prime p → 2 < p → Odd p) ∧
    (∃ n : ℕ, 2 < n ∧ Odd n ∧ ¬ Nat.Prime n) := by
  exact ⟨fun _ hp h => hp.odd_of_ne_two h.ne', 9, by decide, ⟨4, rfl⟩, by norm_num⟩

abbrev OddCompositeRefutesPrimeConverse := exercise_A_7_2

theorem exercise_A_7_3 :
    ¬ (∀ f : ℝ → ℝ, Continuous f → Differentiable ℝ f) ∧
    (∀ f : ℝ → ℝ, ¬ Continuous f → ¬ Differentiable ℝ f) := by
  constructor
  · exact fun h => p983_l12.2 (h abs p983_l12.1 0)
  · exact fun f => (p981_l10 _ _).mp (p983_l6 f)

abbrev DifferentiabilityConverseAndContrapositive := exercise_A_7_3

end Bruckner.ElementaryRealAnalysis.AppendixA
