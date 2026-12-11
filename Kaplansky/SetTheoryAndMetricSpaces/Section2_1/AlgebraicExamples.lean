import Kaplansky.SetTheoryAndMetricSpaces.Section2_1.Countability
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_1

theorem algebraicExamples :
    ∃ c : ℝ, c ^ 3 = 3 ∧
      IsAlgebraic ℚ (Real.sqrt 2) ∧ IsAlgebraic ℚ (c / 2) ∧
      IsAlgebraic ℚ (Real.sqrt 2 + Real.sqrt 3) ∧
      (Real.sqrt 2) ^ 2 - 2 = 0 ∧
      8 * (c / 2) ^ 3 - 3 = 0 ∧
      (Real.sqrt 2 + Real.sqrt 3) ^ 4 - 10 * (Real.sqrt 2 + Real.sqrt 3) ^ 2 + 1 = 0 := by
  obtain ⟨c, hc⟩ := (NNReal.powOrderIso 3 (by decide)).surjective 3
  have hc' : (c : ℝ) ^ 3 = 3 := congrArg (fun x : NNReal => (x : ℝ)) hc
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha2 : IsAlgebraic ℚ (Real.sqrt 2) :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [h2]; exact isAlgebraic_nat 2)
  have ha3 : IsAlgebraic ℚ (Real.sqrt 3) :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [h3]; exact isAlgebraic_nat 3)
  have hac : IsAlgebraic ℚ (c : ℝ) :=
    IsAlgebraic.of_pow (n := 3) (by decide) (by rw [hc']; exact isAlgebraic_nat 3)
  refine ⟨c, hc', ha2, (by simpa [div_eq_mul_inv] using hac.mul (isAlgebraic_nat 2).inv), ha2.add ha3, by linarith, ?_, ?_⟩
  · nlinarith [hc']
  · have hprod : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by rw [mul_pow, h2, h3]; norm_num
    have hsum : (Real.sqrt 2 + Real.sqrt 3) ^ 2 = 5 + 2 * (Real.sqrt 2 * Real.sqrt 3) := by
      nlinarith [h2, h3]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsum]
    nlinarith [hprod]
abbrev AlgebraicRootExamples := algebraicExamples

theorem boundedCoefficientsFinite (n : ℕ) (k : ℤ) :
    Set.Finite {p : Polynomial ℤ | p.natDegree ≤ n ∧ ∀ i, |p.coeff i| ≤ k} := by
  classical
  let P := {p : Polynomial ℤ // p.natDegree ≤ n ∧ ∀ i, |p.coeff i| ≤ k}
  let code (p : P) : Fin (n + 1) → Set.Icc (-k) k :=
    fun i => ⟨p.val.coeff i, abs_le.mp (p.property.2 i)⟩
  have hi : Function.Injective code := by
    intro p q h
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    by_cases hin : i ≤ n
    · exact congrArg Subtype.val (congrFun h ⟨i, by omega⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := p.property.1; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := q.property.1; omega)]
  exact Set.finite_coe_iff.mp (show Finite P from Finite.of_injective code hi)
abbrev BoundedDegreeAndCoefficientsAreFinite := boundedCoefficientsFinite
end Kaplansky.SetTheoryAndMetricSpaces.Section2_1


