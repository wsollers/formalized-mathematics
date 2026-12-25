import Tao.Analysis2.Chapter04.PowerExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Example 4.2.2 (PDF 82). Use the geometric sum with constant term
restored. At the centers 0 and 2 the respective ratios are x and −(x−2). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Set Filter Topology

variable {a : ℝ}

def reciprocal (x : ℝ) := 1/(1-x)
def reciprocalCoefficients (a : ℝ) (n : ℕ) := (1-a)⁻¹^(n+1)

/-- Restore the constant term in the geometric series of Exercise 3.2.2(c). -/
lemma orderedGeometricSum {q : ℝ} (inside : |q| < 1) :
    NumericalSeriesSumsTo (fun i => q^i) (1/(1-q)) := by
  have member : q ∈ Chapter03.openSegment := abs_lt.mp inside
  have limit : Tendsto (fun n => geometricPartial n q) atTop (𝓝 (q/(1-q))) :=
    convergenceBridge.mp (exercise_3_2_2_c.1 ⟨q, member⟩)
  have nonzero : 1-q ≠ 0 := sub_ne_zero.mpr member.2.ne'
  rw [show 1/(1-q) = q/(1-q) + 1 by field_simp; ring]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (limit.add_const 1).congr (fun n => restoreConstant q n)

theorem reciprocalExpansion (ha : a ≠ 1) :
    Expansion ({1}ᶜ) reciprocal a |1-a| (reciprocalCoefficients a) := by
  have center : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  have positive := abs_pos.mpr center
  have subset : centered a |1-a| ⊆ ({1}ᶜ : Set ℝ) := by
    intro x hx equal
    rw [mem_singleton_iff] at equal
    exact lt_irrefl _ (equal ▸ memCentered.mp hx)
  apply expansionOfSums positive subset
  intro x hx
  have denominator : 1-x ≠ 0 := sub_ne_zero.mpr (show x ≠ 1 from subset hx).symm
  have inside : |(x-a)/(1-a)| < 1 := by
    rw [abs_div, div_lt_one positive]
    exact memCentered.mp hx
  have term : terms a (reciprocalCoefficients a) x =
      fun n => (1-a)⁻¹ * ((x-a)/(1-a))^n := by
    funext n
    rw [terms, PowerTerm, definition_4_1_1, reciprocalCoefficients, pow_succ, div_eq_mul_inv, mul_pow]
    ring
  have value : reciprocal x = (1-a)⁻¹ * (1/(1-(x-a)/(1-a))) := by
    rw [show 1-(x-a)/(1-a) = (1-x)/(1-a) by field_simp; ring]
    unfold reciprocal
    field_simp
  rw [term, value]
  simpa only [Finset.mul_sum] using (orderedGeometricSum inside).const_mul (1-a)⁻¹

theorem example_4_2_2 :
    Expansion ({1}ᶜ) reciprocal 0 1 (fun _ => 1) ∧
      Expansion ({1}ᶜ) reciprocal 2 1 (fun n => (-1)^(n+1)) := by
  constructor
  · have coefficients : reciprocalCoefficients 0 = fun _ => 1 := by
      funext n
      simp [reciprocalCoefficients]
    simpa [coefficients] using reciprocalExpansion (a := 0) (by norm_num)
  · have coefficients : reciprocalCoefficients 2 = fun n => (-1)^(n+1) := by
      funext n
      norm_num [reciprocalCoefficients]
    rw [← coefficients]
    convert reciprocalExpansion (a := 2) (by norm_num) using 1
    norm_num

abbrev ReciprocalAtZeroAndTwo := example_4_2_2

/-- Exercise 4.2.2 (PDF 85). The distance from the center to the
excluded point gives a positive radius at every point of the domain. -/
theorem exercise_4_2_2 : RealAnalyticOn ({1}ᶜ) reciprocal := by
  refine ⟨isClosed_singleton.isOpen_compl, ?_⟩
  intro center member
  have away : center ≠ 1 := member
  exact ⟨|1-center|, reciprocalCoefficients center, reciprocalExpansion away⟩

abbrev ReciprocalAnalyticOffPole := exercise_4_2_2

/-- At degree n > 0 the nth root of 2^(n+1) is 2 times the
nth root of 2. This tends to 2 as the exponent 1/n tends to zero. -/
lemma twicePowerRootLimit :
    Tendsto (coefficientRoots (fun n => (2:ℝ)^(n+1))) atTop (𝓝 2) := by
  have reciprocalLimit : Tendsto (fun i : ℕ => ((i+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have factor := (tendsto_const_nhds (x := (2:ℝ))).rpow reciprocalLimit (Or.inl two_ne_zero)
  have product := factor.const_mul 2
  rw [Real.rpow_zero, mul_one] at product
  apply product.congr
  intro i
  rw [coefficientRootAt, abs_of_pos (by positivity), pow_succ _ (i+1),
    Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero i)]

/-- Remark 4.2.13 (PDF 84). At one half the geometric ratio is
2(x−1/2), and the root test gives radius 1/2. -/
theorem remark_4_2_13 :
    Expansion ({1}ᶜ) reciprocal 0 1 (fun _ => 1) ∧
    Expansion ({1}ᶜ) reciprocal (1/2) (1/2) (fun n => 2^(n+1)) ∧
    Radius (fun n => 2^(n+1)) = 1/2 := by
  refine ⟨example_4_2_2.1, ?_, ?_⟩
  · have coefficients : reciprocalCoefficients (1/2) = fun n => 2^(n+1) := by
      funext n
      norm_num [reciprocalCoefficients]
    rw [← coefficients]
    have expansion := reciprocalExpansion (a := 1/2) (by norm_num)
    norm_num at expansion
    exact expansion
  · rw [Radius, definition_4_1_3, rootUpperLimitOfTendsto twicePowerRootLimit]
    norm_num [one_div]

abbrev ReciprocalAtDistinctCenters := remark_4_2_13

end

end Tao.Analysis2.Chapter04
