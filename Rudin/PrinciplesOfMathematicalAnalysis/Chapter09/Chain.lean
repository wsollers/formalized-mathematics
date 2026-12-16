import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V} {A B : V →L[ℝ] W}

theorem example_9_14 (A : V →L[ℝ] W) (x : V) :
    fderiv ℝ A x = A ∧ ∀ h, A (x+h) - A x = A h :=
  ⟨A.hasFDerivAt.fderiv, fun h => by rw [map_add, add_sub_cancel_left]⟩
noncomputable abbrev LinearDerivative := @example_9_14

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {g : W → U}

theorem theorem_9_15 {D : W →L[ℝ] U} (hf : HasFDerivAt f A x) (hg : HasFDerivAt g D (f x)) :
    HasFDerivAt (g ∘ f) (D.comp A) x := hg.comp x hf
noncomputable abbrev TotalChainRule := @theorem_9_15

theorem theorem_9_15_estimate (A : V →L[ℝ] W) (D : W →L[ℝ] U)
    (h : V) (k : W) (z : U) (ε η : ℝ) (p : 0 ≤ η)
    (a : ‖k - A h‖ = ε * ‖h‖) (b : ‖z - D k‖ = η * ‖k‖) :
    ‖k‖ ≤ (‖A‖ + ε) * ‖h‖ ∧
    ‖z - D (A h)‖ ≤ (‖D‖ * ε + (‖A‖ + ε) * η) * ‖h‖ := by
  have s : ‖k‖ ≤ (‖A‖ + ε) * ‖h‖ := by
    linarith [norm_sub_norm_le k (A h), A.le_opNorm h]
  refine ⟨s, ?_⟩
  have t := D.le_opNorm (k - A h)
  rw [map_sub, a] at t
  have tri := dist_triangle z (D k) (D (A h))
  simp only [dist_eq_norm] at tri
  linarith [ mul_le_mul_of_nonneg_left s p]
noncomputable abbrev ChainRemainderEstimate := @theorem_9_15_estimate

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
