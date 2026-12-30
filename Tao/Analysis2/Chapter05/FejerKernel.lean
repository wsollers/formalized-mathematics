import Tao.Analysis2.Chapter05.FejerSquare
import Tao.Analysis2.Chapter05.PeriodicApproximateIdentity

/-! PDF 117–118. Normalize the triangular sum. The squared sum
identity gives reality and nonnegativity. Its constant coefficient
gives the integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

def fejerWeight (N : ℕ) (n : ℤ) : ℂ := 1 - (n.natAbs:ℂ) / N

def p117_l45 (N : ℕ) := trigSum N (fejerWeight N)

abbrev FejerKernel := p117_l45

theorem p117_l58 (N : ℕ) : TrigPolynomial (FejerKernel N) := trigSumPolynomial ..

abbrev FejerKernelPolynomial := p117_l58

theorem p118_l04 {N : ℕ} (hN : 0 < N) (x : ℝ) :
    FejerKernel N x = ((‖characterSum N x‖^2 / (N:ℝ) : ℝ) : ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,mul_comm,← countCharacterPairs,
    FejerKernel,p117_l45,trigSumAt,triangularSum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  unfold fejerWeight
  field_simp

abbrev FejerKernelSquaredSum := @p118_l04

theorem p118_l33 {N : ℕ} (hN : 0 < N) (k : ℤ) : FejerKernel N k = N := by
  have ht (m : ℕ) : character m k = 1 := by
    have he := p108_l29 (p113_l29 m).1 k 0
    simpa only [zero_add,character,definition_5_3_1,harmonicAtZero] using he
  have hs : characterSum N k = N := by simp [characterSum,ht]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [p118_l04 hN,hs,Complex.norm_natCast,sq, mul_div_cancel_right₀ _ hn,
    Complex.ofReal_natCast]

abbrev FejerValueAtInteger := @p118_l33

theorem p118_l34 {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (FejerKernel N x).im = 0 ∧ 0 ≤ (FejerKernel N x).re := by
  rw [p118_l04 hN,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,by positivity⟩

abbrev FejerKernelNonnegative := @p118_l34

/-- PDF 118, lines 34–56. Integrate the finite expansion term
by term. Only the coefficient of the constant character survives. -/
theorem p118_l35 (N : ℕ) : ComplexArea 0 1 (FejerKernel N) 1 := by
  let term := fun n : ℤ => characterTerm (fejerWeight N n) n
  let mass := fun n : ℤ => fejerWeight N n * (if n = 0 then 1 else 0)
  have integrate (s : Finset ℤ) :
      ComplexArea 0 1 (∑ n ∈ s, term n) (∑ n ∈ s, mass n) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using continuousComplexArea zero_le_one
        (show Continuous (0 : ℝ → ℂ) from continuous_const)
    | @insert n s absent prior =>
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact ((characterIntegral n).scale (fejerWeight N n)).add prior
  have containsZero : (0 : ℤ) ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
  have area := integrate (frequencyBand N)
  have one : ∑ n ∈ frequencyBand N, mass n = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 containsZero]
    · simp [mass, fejerWeight]
    · intro n _ nonzero
      simp [mass, nonzero]
  rw [one] at area
  exact area

abbrev FejerKernelMass := p118_l35

end

end Tao.Analysis2.Chapter05
