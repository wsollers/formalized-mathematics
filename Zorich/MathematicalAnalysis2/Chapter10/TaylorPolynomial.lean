import Zorich.MathematicalAnalysis2.Chapter10.TaylorShift
import Zorich.MathematicalAnalysis2.Chapter10.ConstantDifferential
import Mathlib.Data.Nat.Factorial.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget TaylorShift Set

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  (U : Set X) (f : X → Y) (x : X)

-- PDF 103:42–47. At order zero the tuple is empty, giving f(x).
def taylorPolynomial (n : ℕ) (h : X) : Y :=
  ∑ j ∈ Finset.range (n + 1), ((j.factorial : K)⁻¹) • power K U f x j h

theorem taylorPolynomial_zeroOrder (h : X) : taylorPolynomial K U f x 0 h = f x := by
  simp only [taylorPolynomial, Nat.zero_add, Finset.sum_range_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul]
  rfl

theorem taylorPolynomial_succ (n : ℕ) (h : X) :
    taylorPolynomial K U f x (n + 1) h = taylorPolynomial K U f x n h +
      (((n + 1).factorial : K)⁻¹) • power K U f x (n + 1) h :=
  Finset.sum_range_succ _ _

theorem taylorPolynomial_atZero (n : ℕ) : taylorPolynomial K U f x n 0 = f x := by
  induction n with
  | zero => exact taylorPolynomial_zeroOrder K U f x 0
  | succ n previous =>
    rw [taylorPolynomial_succ, previous]
    have vanishes : power K U f x (n + 1) 0 = 0 := by
      unfold power
      rw [← evaluateTupleValue]
      exact MultilinearMap.map_coord_zero _ (0 : Fin (n + 1)) rfl
    rw [vanishes, smul_zero, add_zero]

variable {K U f x}

-- Formula (10.69) contributes the factor n+1 and leaves the last
-- slot open. It cancels the same factor in the factorial.
private theorem addTaylorTerm (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : X) (d : definition_10_3_1 univ (taylorPolynomial K U f x n) h K) :
    let D := definition_10_5_1 K U f 1
    ∃ next : definition_10_3_1 univ (taylorPolynomial K U f x (n + 1)) h K,
      differentialAt next = differentialAt d +
        ((n.factorial : K)⁻¹) • power K (Y := ↥(continuousLinearSubspace K X Y))
          D.domain D.representative x n h := by
  obtain ⟨term, value⟩ := formula_10_69 n member h
  rw [TaylorShift.lastSlot K U f n member] at value
  obtain ⟨sum, derivative⟩ := p080_l03 isOpen_univ (mem_univ h) d term 1
    (((n + 1).factorial : K)⁻¹)
  rw [one_smul K (differentialAt d), value] at derivative
  have polynomial : taylorPolynomial K U f x (n + 1) =
      (1 : K) • taylorPolynomial K U f x n + (((n + 1).factorial : K)⁻¹) • formula_10_68 n member := by
    funext z
    rw [one_smul, taylorPolynomial_succ, TaylorShift.diagonal K U f n member]
    rfl
  rw [polynomial]
  refine ⟨sum, derivative.trans ?_⟩
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), mul_one]
  rfl

-- PDF 104:7–21. Differentiating the polynomial in the increment h
-- gives the polynomial for f′ with one fewer term.
theorem taylorPolynomial_derivative (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) (h : X) :
    let D := definition_10_5_1 K U f 1
    ∃ d : definition_10_3_1 univ (taylorPolynomial K U f x (n + 1)) h K,
      differentialAt d = taylorPolynomial K (Y := ↥(continuousLinearSubspace K X Y))
        D.domain D.representative x n h := by
  induction n with
  | zero =>
    obtain ⟨d, zero⟩ := example_10_3_1 K (x := h) (U := univ) (by simp)
      (fun z _ => taylorPolynomial_zeroOrder K U f x z)
    obtain ⟨next, value⟩ := addTaylorTerm 0 member h d
    refine ⟨next, value.trans ?_⟩
    rw [zero, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      taylorPolynomial_zeroOrder]
    rfl
  | succ n previous =>
    obtain ⟨d, derivative⟩ := previous (interior_subset
      (derivativeDomainInterior K U f (n + 1) member))
    obtain ⟨next, value⟩ := addTaylorTerm (n + 1) member h d
    refine ⟨next, value.trans ?_⟩
    rw [derivative, taylorPolynomial_succ]

end
end Zorich.MathematicalAnalysis2.Chapter10
