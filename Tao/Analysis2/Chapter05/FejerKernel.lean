import Tao.Analysis2.Chapter05.FejerSquare

/-! PDF 117–118. Normalize the triangular sum. The squared sum
identity gives reality and nonnegativity. Its constant coefficient
gives the integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

def definition_5_4_5 (ε δ : ℝ) (f : ℝ → ℂ) :=
  0 < ε ∧ 0 < δ ∧ δ < 1/2 ∧ ContinuousPeriodic f ∧
    (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧ complexIntegral 0 1 f = 1 ∧
    ∀ x, δ ≤ |x| → |x| ≤ 1-δ → (f x).re < ε

abbrev PeriodicApproximateIdentity := definition_5_4_5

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

theorem p118_l35 (N : ℕ) : complexIntegral 0 1 (FejerKernel N) = 1 := by
  have he := corollary_5_3_6_coeff N (fejerWeight N) 0
  have hz : (0:ℤ) ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
  rw [truncated,if_pos hz,PeriodicInner,definition_5_2_1,characterZero] at he
  simpa [FejerKernel,p117_l45,fejerWeight] using he

abbrev FejerKernelMass := p118_l35

end

end Tao.Analysis2.Chapter05
