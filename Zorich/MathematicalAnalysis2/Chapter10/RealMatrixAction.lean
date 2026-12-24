import Zorich.MathematicalAnalysis2.Chapter10.MapsBetweenProducts
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped Matrix

-- PDF 68:45–48. A linear map from ℝ into ℝ is multiplication
-- by its value at one. This is the number aᵢⱼ in the printed formula.
theorem realEntryAction (entry : ℝ →ₗ[ℝ] ℝ) (t : ℝ) :
    entry t = entry 1 * t := by
  calc
    entry t = entry (t • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = t * entry 1 := entry.map_smul t 1
    _ = entry 1 * t := mul_comm _ _

-- Replace each map in (10.23) by its scalar coefficient.
-- Applying the resulting matrix to the j-th unit vector recovers column j.
theorem p068_l45 {m n : ℕ} (A : (Fin m → ℝ) → (Fin n → ℝ)) :
    definition_10_2_1 ℝ A ↔
      ∃! M : Matrix (Fin n) (Fin m) ℝ, ∀ x, A x = M *ᵥ x := by
  constructor
  · intro linear
    obtain ⟨entries, expansion⟩ := (example_10_2_11 ℝ A).mp linear
    let M := Matrix.of fun i j => entries i j 1
    have action (x : Fin m → ℝ) : A x = M *ᵥ x := by
      rw [expansion x]
      funext i
      exact Finset.sum_congr rfl fun j _ => realEntryAction (entries i j) (x j)
    refine ⟨M, action, ?_⟩
    intro N agrees
    apply Matrix.ext
    intro i j
    have column := (agrees (Pi.single j 1)).symm.trans (action (Pi.single j 1))
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at column
    exact congrFun column i
  rintro ⟨M,action,_⟩
  apply (example_10_2_11 ℝ A).mpr
  exact ⟨fun i j => LinearMap.mulLeft ℝ (M i j), action⟩

abbrev RealMatrixRepresentation := @p068_l45

end Zorich.MathematicalAnalysis2.Chapter10
