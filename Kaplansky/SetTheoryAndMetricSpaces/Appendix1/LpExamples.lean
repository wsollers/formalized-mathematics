import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1
open Set TopologicalSpace
open scoped ENNReal InnerProductSpace

theorem finiteDimensionalNorms (n : ℕ) :
    (∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ = Real.sqrt (∑ i, a i ^ 2)) ∧
    (∀ a : PiLp ∞ (fun _ : Fin n => ℝ), ‖a‖ = ⨆ i, |a i|) ∧
    (∀ a : PiLp 1 (fun _ : Fin n => ℝ), ‖a‖ = ∑ i, |a i|) := by
  refine ⟨?_,?_,?_⟩
  · intro a; simpa only [Real.norm_eq_abs,sq_abs] using PiLp.norm_eq_of_L2 a
  · intro a; simpa only [Real.norm_eq_abs] using PiLp.norm_eq_ciSup a
  · intro a; simpa only [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 a
abbrev FiniteDimensionalNorms := finiteDimensionalNorms

theorem finiteInnerProductFormula (n : ℕ) (a b c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    inner ℝ a b = ∑ i, a i * b i ∧ inner ℝ a b = inner ℝ b a ∧
    inner ℝ (a+b) c = inner ℝ a c + inner ℝ b c ∧
    inner ℝ a (b+c) = inner ℝ a b + inner ℝ a c ∧
    inner ℝ (t • a) b = t * inner ℝ a b ∧
    inner ℝ a (t • b) = t * inner ℝ a b ∧ inner ℝ a a = ‖a‖^2 := by
  refine ⟨?_,(real_inner_comm a b).symm,inner_add_left _ _ _,inner_add_right _ _ _,?_,?_,real_inner_self_eq_norm_sq _⟩
  · simp only [PiLp.inner_apply,Real.inner_apply]
  · exact real_inner_smul_left _ _ _
  · exact inner_smul_right _ _ _
abbrev FiniteInnerProductFormula := finiteInnerProductFormula

theorem finiteCauchySchwarz (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
abbrev FiniteCauchySchwarz := finiteCauchySchwarz

theorem euclideanTriangleInequality (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) :
    ‖a+b‖ ≤ ‖a‖+‖b‖ := norm_add_le a b
abbrev EuclideanTriangleInequality := euclideanTriangleInequality

theorem summableSequenceNorm :
    (∀ a : ℕ → ℝ, Memℓp a 1 ↔ Summable (fun i => |a i|)) ∧
    (∀ a : lp (fun _ : ℕ => ℝ) 1, ‖a‖ = ∑' i, |a i|) := by
  constructor
  · intro a
    simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using
      (memℓp_gen_iff (f := a) (by norm_num : 0 < (1 : ℝ≥0∞).toReal))
  · intro a
    simpa only [ENNReal.toReal_one,one_div_one,Real.rpow_one,Real.norm_eq_abs] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a
abbrev SummableSequenceNorm := summableSequenceNorm

theorem summableSequencesAdd (a b : lp (fun _ : ℕ => ℝ) 1) :
    Memℓp (fun i => a i+b i) 1 ∧ ‖a+b‖ ≤ ‖a‖+‖b‖ :=
  ⟨lp.memℓp (a+b),norm_add_le _ _⟩
abbrev SummableSequencesAdd := summableSequencesAdd

theorem squareSummableSequenceNorm :
    (∀ a : ℕ → ℝ, Memℓp a 2 ↔ Summable (fun i => a i ^ 2)) ∧
    (∀ a : lp (fun _ : ℕ => ℝ) 2, ‖a‖ = Real.sqrt (∑' i, a i ^ 2)) := by
  constructor
  · intro a
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
      (memℓp_gen_iff (f := a) (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
  · intro a
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow]
abbrev SquareSummableSequenceNorm := squareSummableSequenceNorm

theorem squareSummableSequencesAdd (a b : lp (fun _ : ℕ => ℝ) 2) :
    Memℓp (fun i => a i+b i) 2 ∧ ‖a+b‖ ≤ ‖a‖+‖b‖ :=
  ⟨lp.memℓp (a+b),norm_add_le _ _⟩
abbrev SquareSummableSequencesAdd := squareSummableSequencesAdd

theorem infiniteCauchySchwarz (a b : lp (fun _ : ℕ => ℝ) 2) :
    Summable (fun i => |a i*b i|) ∧ inner ℝ a b = ∑' i, a i*b i ∧
    |∑' i, a i*b i| ≤ ‖a‖*‖b‖ := by
  have he : inner ℝ a b = ∑' i, a i*b i := by
    simpa only [Real.inner_apply,mul_comm] using lp.inner_eq_tsum (𝕜 := ℝ) a b
  refine ⟨?_,he,?_⟩
  · simpa only [Real.inner_apply,mul_comm] using (lp.summable_inner (𝕜 := ℝ) a b).abs
  · rw [← he]; exact abs_real_inner_le_norm a b
abbrev InfiniteCauchySchwarz := infiniteCauchySchwarz

theorem sequenceHilbertSpace :
    CompleteSpace (lp (fun _ : ℕ => ℝ) 2) ∧
    SeparableSpace (lp (fun _ : ℕ => ℝ) 2) ∧
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) ∧
    Nonempty (HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) := default
  refine ⟨inferInstance,?_,?_,⟨b⟩⟩
  · have hs := ((countable_range b).isSeparable.span (R := ℝ)).closure
    rw [← Submodule.topologicalClosure_coe, b.dense_span] at hs
    exact isSeparable_univ_iff.mp hs
  · intro h
    letI := h
    have hf : Finite ℕ := b.orthonormal.linearIndependent.finite
    letI := hf
    exact not_finite ℕ
abbrev SequenceHilbertSpace := sequenceHilbertSpace
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
