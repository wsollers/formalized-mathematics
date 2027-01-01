import Copson.MetricSpaces.Chapter09.Schwarz

noncomputable section
namespace Copson.MetricSpaces.Chapter09

def p145_l23 {E : Type*} (pairing : E → E → ℂ) (x : E) := Real.sqrt (pairing x x).re
abbrev DiagonalNorm {E : Type*} (pairing : E → E → ℂ) := p145_l23 pairing

section Sums
variable {K E : Type*} [RCLike K] [AddCommGroup E] [Module K E]
  {scalars : K →+* ℂ} {pairing : E → E → ℂ} (laws : IsInnerForm scalars pairing)
include laws

theorem p145_l24 (x : E) : pairing x x = ((DiagonalNorm pairing x ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · exact (Real.sq_sqrt (laws.nonnegative x)).symm
  · exact diagonalImaginaryPart laws x
abbrev DiagonalIsSquaredNorm := @p145_l24

theorem p145_l27 (x y : E) : pairing (x + y) (x + y) =
    pairing x x + pairing x y + pairing y x + pairing y y := by
  rw [laws.addFirst, secondSlotAdd laws, secondSlotAdd laws, add_assoc _ (pairing y x)]
abbrev ExpandInnerSum := @p145_l27

theorem p145_l28 (x y : E) :
    DiagonalNorm pairing (x + y) ^ 2 =
      DiagonalNorm pairing x ^ 2 + 2 * (pairing x y).re + DiagonalNorm pairing y ^ 2 := by
  unfold DiagonalNorm p145_l23
  rw [Real.sq_sqrt (laws.nonnegative _), Real.sq_sqrt (laws.nonnegative _),
    Real.sq_sqrt (laws.nonnegative _), p145_l27 laws, ← laws.swap x y]
  simp only [Complex.add_re, Complex.conj_re]
  ring
abbrev NormSquareExpansion := @p145_l28

theorem p145_l29 (x y : E) :
    DiagonalNorm pairing (x + y) ^ 2 ≤
      DiagonalNorm pairing x ^ 2 + 2 * ‖pairing x y‖ + DiagonalNorm pairing y ^ 2 := by
  rw [p145_l28 laws]
  linarith [Complex.re_le_norm (pairing x y)]
abbrev ReplaceRealPartByModulus := @p145_l29
end Sums

theorem p145_l25 {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm (RingHom.id ℂ) pairing) :
    letI : Norm E := ⟨DiagonalNorm pairing⟩
    NormLaws ℂ E :=
  (complexCore laws).toNormedSpaceCore
abbrev ComplexDiagonalNormLaws := @p145_l25

theorem p145_l25_real {E : Type*} [AddCommGroup E] [Module ℝ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm Complex.ofRealHom pairing) :
    letI : Norm E := ⟨DiagonalNorm pairing⟩
    NormLaws ℝ E :=
  (realCore laws).toNormedSpaceCore
abbrev RealDiagonalNormLaws := @p145_l25_real

theorem p145_l30_counterexample :
    ∃ (pairing : ℂ → ℂ → ℂ) (x y : ℂ), IsInnerForm Complex.ofRealHom pairing ∧
      DiagonalNorm pairing x ^ 2 + 2 * DiagonalNorm pairing x * DiagonalNorm pairing y +
        DiagonalNorm pairing y ^ 2 <
      DiagonalNorm pairing x ^ 2 + 2 * ‖pairing x y‖ + DiagonalNorm pairing y ^ 2 := by
  obtain ⟨pairing, laws, fails⟩ := p145_l12_counterexample
  refine ⟨pairing, Complex.I, 1, laws, ?_⟩
  have strict : DiagonalNorm pairing Complex.I * DiagonalNorm pairing 1 <
      ‖pairing Complex.I 1‖ := by
    by_contra! reverse
    have squared := pow_le_pow_left₀ (norm_nonneg _) reverse 2
    unfold DiagonalNorm p145_l23 at squared
    rw [mul_pow, Real.sq_sqrt (laws.nonnegative _), Real.sq_sqrt (laws.nonnegative _)] at squared
    exact fails.not_ge squared
  linarith
abbrev ModulusStepCanIncreaseTheEstimate := p145_l30_counterexample

-- Complex scalars assumed because of Errata Copson-057.
theorem p145_l30_corrected {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm (RingHom.id ℂ) pairing) (x y : E) :
    DiagonalNorm pairing x ^ 2 + 2 * ‖pairing x y‖ + DiagonalNorm pairing y ^ 2 ≤
      DiagonalNorm pairing x ^ 2 + 2 * DiagonalNorm pairing x * DiagonalNorm pairing y +
        DiagonalNorm pairing y ^ 2 := by
  have bound : ‖pairing x y‖ ≤ DiagonalNorm pairing x * DiagonalNorm pairing y := by
    unfold DiagonalNorm p145_l23
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (laws.nonnegative _), Real.sq_sqrt (laws.nonnegative _)]
    exact p145_l12_corrected laws x y
  linarith
abbrev ComplexModulusEstimate := @p145_l30_corrected

theorem p145_l31 {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm (RingHom.id ℂ) pairing) (x y : E) :
    DiagonalNorm pairing (x + y) ≤ DiagonalNorm pairing x + DiagonalNorm pairing y := by
  refine le_of_sq_le_sq ?_ ?_
  · exact (p145_l29 laws x y).trans ((p145_l30_corrected laws x y).trans_eq (by ring))
  · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
abbrev ComplexInnerTriangle := @p145_l31

theorem p145_l31_real {E : Type*} [AddCommGroup E] [Module ℝ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm Complex.ofRealHom pairing) (x y : E) :
    DiagonalNorm pairing (x + y) ≤ DiagonalNorm pairing x + DiagonalNorm pairing y := by
  have bound : (pairing x y).re ≤ DiagonalNorm pairing x * DiagonalNorm pairing y := by
    unfold DiagonalNorm p145_l23
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (laws.nonnegative _), Real.sq_sqrt (laws.nonnegative _)]
    exact p145_l12_real laws x y
  refine le_of_sq_le_sq ?_ ?_
  · rw [p145_l28 laws]
    linarith
  · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
abbrev RealInnerTriangleByRealPart := @p145_l31_real

theorem p146_l02 {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm (RingHom.id ℂ) pairing) :
    Chapter02.IsMetric (fun x y : E => DiagonalNorm pairing (x - y)) := by
  letI : Norm E := ⟨DiagonalNorm pairing⟩
  exact p143_l17 (K := ℂ) (E := E) (p145_l25 laws)
abbrev ComplexInnerMetric := @p146_l02

theorem p146_l02_real {E : Type*} [AddCommGroup E] [Module ℝ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm Complex.ofRealHom pairing) :
    Chapter02.IsMetric (fun x y : E => DiagonalNorm pairing (x - y)) := by
  letI : Norm E := ⟨DiagonalNorm pairing⟩
  exact p143_l17 (K := ℝ) (E := E) (p145_l25_real laws)
abbrev RealInnerMetric := @p146_l02_real

abbrev p146_l05 (K E : Type*) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E] :=
  CompleteSpace E
abbrev IsHilbert := p146_l05

end Copson.MetricSpaces.Chapter09
