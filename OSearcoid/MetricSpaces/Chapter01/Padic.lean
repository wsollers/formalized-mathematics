import OSearcoid.MetricSpaces.Chapter01.Metrics
import Mathlib.NumberTheory.Padics.PadicNorm

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable (p : ℕ) [prime : Fact p.Prime]

def primeLength (p : ℕ) (x : ℚ) : ℝ := padicNorm p x

include prime

theorem p025_l41 {x : ℚ} (nonzero : x ≠ 0) :
    (∃! k : ℤ, ∃ r : ℤ, ∃ s : ℕ, 0 < s ∧ ¬ (p : ℤ) ∣ r ∧ ¬ p ∣ s ∧
      x = (p : ℚ)^k * ((r : ℚ) / s)) ∧
    primeLength p x = (p : ℝ)^(-padicValRat p x) ∧ primeLength p 0 = 0 := by
  have primeNe : (p : ℚ) ≠ 0 := by exact_mod_cast prime.out.ne_zero
  refine ⟨⟨padicValRat p x, ?_, ?_⟩, ?_, by simp [primeLength]⟩
  · let power := (p : ℚ) ^ padicValRat p x
    let unit := x / power
    have unitNe : unit ≠ 0 := div_ne_zero nonzero (zpow_ne_zero _ primeNe)
    have valZero : padicValRat p unit = 0 := by
      unfold unit power
      rw [padicValRat.div nonzero (zpow_ne_zero _ primeNe), padicValRat.zpow,
        padicValRat.self prime.out.one_lt, mul_one, sub_self]
    have same : padicValNat p unit.num.natAbs = padicValNat p unit.den := by
      rw [padicValRat_def, padicValInt] at valZero
      exact_mod_cast sub_eq_zero.mp valZero
    have numNe : unit.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr unitNe)
    have sameDvd : p ∣ unit.num.natAbs ↔ p ∣ unit.den := by
      rw [dvd_iff_padicValNat_ne_zero numNe, dvd_iff_padicValNat_ne_zero unit.den_nz, same]
    have noDen : ¬ p ∣ unit.den := fun divides =>
      Nat.not_coprime_of_dvd_of_dvd prime.out.one_lt (sameDvd.mpr divides) divides unit.reduced
    refine ⟨unit.num, unit.den, unit.pos, ?_, noDen, ?_⟩
    · rw [Int.natCast_dvd]; exact mt sameDvd.mp noDen
    rw [unit.num_div_den]
    change x = power * (x / power)
    rw [mul_comm, div_mul_cancel₀ _ (show power ≠ 0 from zpow_ne_zero _ primeNe)]
  · rintro k ⟨r, s, positive, numerator, denominator, expression⟩
    have rNe : (r : ℚ) ≠ 0 := by
      exact_mod_cast (show r ≠ 0 from fun zero => numerator (by simp [zero]))
    have sNe : (s : ℚ) ≠ 0 := by positivity
    rw [expression, padicValRat.mul (zpow_ne_zero _ primeNe) (div_ne_zero rNe sNe),
      padicValRat.zpow, padicValRat.self prime.out.one_lt, padicValRat.div rNe sNe,
      padicValRat.of_int, padicValRat.of_nat, padicValInt.eq_zero_of_not_dvd numerator,
      padicValNat.eq_zero_of_not_dvd denominator]
    simp
  unfold primeLength
  rw [padicNorm.eq_zpow_of_nonzero nonzero, Rat.cast_zpow, Rat.cast_natCast]
abbrev UniquePrimeExponent := @p025_l41

theorem primeLengthLaws :
    (∀ x, 0 ≤ primeLength p x) ∧ (∀ x, primeLength p x = 0 ↔ x = 0) ∧
    (∀ x y, primeLength p (x * y) = primeLength p x * primeLength p y) ∧
    ∀ x y, primeLength p (x + y) ≤ max (primeLength p x) (primeLength p y) := by
  unfold primeLength
  refine ⟨fun x => by exact_mod_cast (padicNorm.nonneg (p := p) x), ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro zero
      exact padicNorm.zero_of_padicNorm_eq_zero (p := p) (by exact_mod_cast zero)
    rintro rfl; simp
  · intro x y; rw [padicNorm.mul, Rat.cast_mul]
  intro x y
  exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := x) (r := y))

theorem example_1_1_16 : IsMetric (fun a b => primeLength p (a - b)) ∧
    ∀ a b c : ℚ, primeLength p (a - c) ≤ max (primeLength p (a - b)) (primeLength p (b - c)) := by
  obtain ⟨nonnegative, separates, _, strong⟩ := primeLengthLaws p
  have ultrametric (a b c : ℚ) :
      primeLength p (a - c) ≤ max (primeLength p (a - b)) (primeLength p (b - c)) := by
    simpa using strong (a - b) (b - c)
  refine ⟨⟨fun a b => nonnegative _, fun a b => (separates _).trans sub_eq_zero, ?_,
    fun a b c => (ultrametric a b c).trans
      (max_le_add_of_nonneg (nonnegative _) (nonnegative _))⟩, ultrametric⟩
  intro a b
  unfold primeLength
  rw [← neg_sub b a, padicNorm.neg]
abbrev RationalUltrametric := @example_1_1_16

end OSearcoid.MetricSpaces.Chapter01
