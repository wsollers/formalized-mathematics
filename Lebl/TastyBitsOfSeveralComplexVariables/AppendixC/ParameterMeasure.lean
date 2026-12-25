import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Integration

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set MeasureTheory

/-- A side-two parameter box has one length factor per parameter. -/
lemma sideTwoBox (k : ℕ) :
    volume.real (Icc (0 : R k) (fun _ => 2)) = (2 : ℝ) ^ k := by
  have ordered : (0 : R k) ≤ (fun _ => 2) := fun _ => by norm_num
  rw [Measure.real, Real.volume_Icc_pi_toReal ordered]
  simp

/-- Page 221, lines 36–40. Write out the k one-dimensional measures in
the chart formula. The printed parenthesis ends with the ambient index
n. In positive codimension the two index sets cannot be identified,
and even the side-two boxes have different volumes. -/
theorem p221_l39_corrected {k n : ℕ} (φ : R k → R n) (U : Set (R k))
    (g : Index n k → R n → ℂ) :
    ParametricIntegral φ U g =
      ∑ S, ∫ t in U, density φ g S t ∂Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) ∧
    (∀ a b : R k, a ≤ b → volume.real (Icc a b) = ∏ j, (b j - a j)) ∧
    (k < n → IsEmpty (Fin k ≃ Fin n) ∧
      volume.real (Icc (0 : R k) (fun _ => 2)) < volume.real (Icc (0 : R n) (fun _ => 2))) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a b order
    exact Real.volume_Icc_pi_toReal order
  · intro lt
    constructor
    · refine ⟨fun e => lt.ne ?_⟩
      simpa using Fintype.card_congr e
    · rw [sideTwoBox, sideTwoBox]
      exact pow_lt_pow_right₀ (by norm_num) lt

abbrev ParameterMeasureFactors := @p221_l39_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
