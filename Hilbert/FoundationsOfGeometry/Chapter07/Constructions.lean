import Hilbert.FoundationsOfGeometry.Chapter02.Models
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Rat.Cast.Order

namespace Hilbert.FoundationsOfGeometry.Chapter07

theorem p082_l17 (K : Subfield ℝ) :
    (∀ x ∈ K, Real.sqrt (1 + x ^ 2) ∈ K) ↔
    (∀ x ∈ K, ∀ y ∈ K, Real.sqrt (x ^ 2 + y ^ 2) ∈ K) := by
  constructor
  · intro closed x inX y inY
    have absMem (z : ℝ) (member : z ∈ K) : |z| ∈ K := by
      rcases le_total 0 z with pos | neg
      · rwa [abs_of_nonneg pos]
      · rw [abs_of_nonpos neg]
        exact K.neg_mem member
    by_cases zero : x = 0
    · simpa [zero, Real.sqrt_sq_eq_abs] using absMem y inY
    rw [Chapter02.p023_l22_corrected x y zero]
    exact K.mul_mem (absMem x inX) (closed _ (K.div_mem inY inX))
  · intro closed x inX
    simpa only [one_pow] using closed 1 K.one_mem x inX
abbrev EquivalentFifthOperations := p082_l17

theorem p082_l40 :
    (Real.sqrt 2 - 1) ^ 2 + Real.sqrt (2 * Real.sqrt 2 - 2) ^ 2 = 1 := by
  have positive := Real.one_lt_sqrt_two
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * Real.sqrt 2 - 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
abbrev UnitHypotenuseExample := p082_l40

theorem p083_l02 : ¬ ∃ y : ℝ, y ^ 2 = -2 * Real.sqrt 2 - 2 := by
  rintro ⟨y, equation⟩
  linarith [sq_nonneg y, Real.sqrt_nonneg 2]
abbrev ConjugateRadicandHasNoRealRoot := p083_l02

theorem p083_l15 (n : ℕ) : ∃ a b c d : ℕ, a^2 + b^2 + c^2 + d^2 = n :=
  Nat.sum_four_squares n
abbrev NaturalFourSquares := p083_l15

def p083_l18 {K : Type*} [Field K] (x : K) : Prop :=
  ∀ embedding : K →+* ℝ, 0 < embedding x
abbrev TotallyPositive := @p083_l18

theorem p083_l23 {K : Type*} [Field K] (noRealPlace : IsEmpty (K →+* ℝ)) (x : K) :
    p083_l18 x := fun embedding => (noRealPlace.false embedding).elim
abbrev NoRealPlaceMakesPositivityVacuous := @p083_l23

theorem theorem_43_constant (q : ℚ) (nonnegative : 0 ≤ q) :
    ∃ a b c d : ℚ, a^2 + b^2 + c^2 + d^2 = q := by
  obtain ⟨a,b,c,d,squares⟩ := p083_l15 (q.num.toNat * q.den)
  have numerator : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonnegative)
  have denominator : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have scaled : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 =
      (q.num.toNat : ℚ) * q.den := by exact_mod_cast squares
  refine ⟨a / (q.den : ℚ), b / (q.den : ℚ), c / (q.den : ℚ), d / (q.den : ℚ), ?_⟩
  calc
    _ = ((a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2) / (q.den : ℚ)^2 := by
      simp only [div_pow, add_div]
    _ = (q.num : ℚ) / q.den := by rw [scaled, numerator]; field_simp
    _ = q := Rat.num_div_den q
abbrev NonnegativeRationalFourSquares := theorem_43_constant

end Hilbert.FoundationsOfGeometry.Chapter07
