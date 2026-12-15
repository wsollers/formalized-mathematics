import Bartle.RealAnalysis.Chapter01.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! §1.2. Integral factors, failed induction and the limits of spot checks. -/

namespace Bartle.RealAnalysis.Chapter01

theorem example_1_2_4_c {R : Type*} [CommRing R] (a b : R) :
    ∀ n : ℕ, 1 ≤ n → a-b ∣ a^n-b^n := by
  apply p025_l10
  · simp
  · rintro k _ ⟨u,hu⟩
    refine ⟨a*u + b^k, ?_⟩
    calc
      _ = a*(a^k-b^k) + b^k*(a-b) := by rw [pow_succ,pow_succ]; ring
      _ = _ := by rw [hu]; ring

theorem p026_l38 (n : ℕ) (hn : 1 ≤ n) : (4 : ℤ) ∣ 11^n-7^n := by
  simpa only [show (11 : ℤ)-7 = 4 by decide] using example_1_2_4_c (11 : ℤ) 7 n hn

private def maximumClaim (n : ℕ) :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → max p q = n → p = q

theorem example_1_2_4_g_counterexample :
    maximumClaim 1 ∧ ¬maximumClaim 2 ∧ ¬(maximumClaim 1 → maximumClaim 2) ∧
    max 1 2 = (2 : ℕ) ∧ ¬1 ≤ (1 : ℕ)-1 := by
  have h : maximumClaim 1 := by intro p q hp hq he; omega
  have k : ¬maximumClaim 2 := fun hh => (by decide : (1 : ℕ) ≠ 2) (hh 1 2 le_rfl (by decide) rfl)
  exact ⟨h,k,fun s => k (s h),rfl,by decide⟩

theorem example_1_2_4_g_corrected (k p q : ℕ) (h : maximumClaim k)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (he : max p q = k+1) : p = q := by
  have := h (p-1) (q-1) (by omega) (by omega) (by omega)
  omega

theorem example_1_2_4_h :
    let p := fun n : ℕ => n^2-n+41
    (∀ n, 1 ≤ n → n ≤ 40 → Nat.Prime (p n)) ∧
    p 41 = 41^2 ∧ 41 ∣ p 41 ∧ ¬Nat.Prime (p 41) := by
  intro p
  constructor
  · intro n h k
    interval_cases n <;> norm_num [p]
  · norm_num [p]

theorem hint_1_2_6 (k : ℕ) :
    (k+1)^3+5*(k+1) = (k^3+5*k)+3*k*(k+1)+6 ∧ 2 ∣ k*(k+1) := by
  refine ⟨by ring,?_⟩
  obtain ⟨a,h|h⟩ := Nat.even_or_odd' k
  · exact ⟨a*(k+1),by rw [h]; ring⟩
  · exact ⟨k*(a+1),by rw [h]; ring⟩

theorem exercise_1_2_6 : ∀ n : ℕ, 1 ≤ n → 6 ∣ n^3 + 5*n := by
  apply p025_l10
  · decide
  · rintro k _ ⟨c,hc⟩
    obtain ⟨e,a,ha⟩ := hint_1_2_6 k
    refine ⟨c+a+1, ?_⟩
    rw [e,hc, mul_assoc 3, ha]
    ring

theorem exercise_1_2_7 : ∀ n : ℕ, 1 ≤ n → (8 : ℤ) ∣ 5^(2*n)-1 := by
  apply p025_l10
  · norm_num
  · rintro k _ ⟨c,hc⟩
    refine ⟨25*c+3, ?_⟩
    rw [Nat.mul_add,mul_one,pow_add,show (5 : ℤ)^2 = 25 by decide]
    linarith

theorem hint_1_2_8 (k : ℕ) :
    (5 : ℤ)^(k+1)-4*((k : ℤ)+1)-1 = (5^k-4*(k : ℤ)-1)+4*(5^k-1) := by
  rw [pow_succ]
  ring

theorem exercise_1_2_8 : ∀ n : ℕ, 1 ≤ n → (16 : ℤ) ∣ 5^n-4*(n : ℤ)-1 := by
  apply p025_l10
  · norm_num
  · rintro k hk ⟨c,hc⟩
    have h : (4 : ℤ) ∣ 5^k-1 := by
      simpa only [one_pow,show (5 : ℤ)-1 = 4 by decide] using example_1_2_4_c (5 : ℤ) 1 k hk
    obtain ⟨d,hd⟩ := h
    refine ⟨c+d, ?_⟩
    push_cast
    rw [hint_1_2_8,hc,hd]
    ring

theorem exercise_1_2_9 : ∀ n : ℕ, 1 ≤ n → 9 ∣ n^3+(n+1)^3+(n+2)^3 := by
  apply p025_l10
  · decide
  · rintro k _ ⟨c,hc⟩
    refine ⟨c+k^2+3*k+3, ?_⟩
    calc
      _ = (k^3+(k+1)^3+(k+2)^3)+9*(k^2+3*k+3) := by ring
      _ = _ := by rw [hc]; ring

theorem exercise_1_2_17 :
    IsGreatest {m : ℕ | 1 ≤ m ∧ ∀ n : ℕ, 1 ≤ n → (m : ℤ) ∣ (n : ℤ)^3-n} 6 := by
  refine ⟨⟨by decide,fun n hn => ?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := exercise_1_2_6 n hn
    refine ⟨(a : ℤ)-n,?_⟩
    have h : (n : ℤ)^3+5*n = 6*a := by exact_mod_cast ha
    change (n : ℤ)^3-n = 6*((a : ℤ)-n)
    linarith
  · intro m hm
    have h : (m : ℤ) ∣ 6 := by
      have he := hm.2 2 (by decide)
      norm_num at he
      exact he
    exact_mod_cast Int.le_of_dvd (by norm_num : (0 : ℤ) < 6) h

abbrev FactorPowerDifference := @example_1_2_4_c
abbrev ElevenAndSeven := @p026_l38
abbrev FailedPredecessorStep := @example_1_2_4_g_counterexample
abbrev PositivePredecessors := @example_1_2_4_g_corrected
abbrev EulerPolynomial := @example_1_2_4_h
abbrev ConsecutiveProduct := @hint_1_2_6
abbrev CubicPlusFive := @exercise_1_2_6
abbrev EvenPowersOfFive := @exercise_1_2_7
abbrev FivePowerStep := @hint_1_2_8
abbrev FivePowerRemainder := @exercise_1_2_8
abbrev ThreeSuccessiveCubes := @exercise_1_2_9
abbrev LargestCubicDivisor := @exercise_1_2_17

end Bartle.RealAnalysis.Chapter01
