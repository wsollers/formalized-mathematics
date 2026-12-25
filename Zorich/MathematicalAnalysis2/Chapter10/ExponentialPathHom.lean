import Zorich.MathematicalAnalysis2.Chapter10.ExponentialPath
import Zorich.MathematicalAnalysis2.Chapter10.ExponentialInverse

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  [CompleteSpace X]
local notation "EndX" => X →L[K] X

-- Every value of the path is a unit by the two inverse identities in 2(c).
def exponentialPathUnit (A : EndX) (t : ℝ) : (EndX)ˣ :=
  let B := (t : K) • A
  let products := exponentialInverseProducts (example_10_3_7 B).2 (example_10_3_7 (-B)).2
  ⟨exponentialPath A t, formula_10_37 (-B), products.2, products.1⟩

-- The two multiples of a fixed operator commute, so 2(b) applies.
theorem exponentialPathAdd (A : EndX) (s t : ℝ) :
    exponentialPath A (s + t) = exponentialPath A s * exponentialPath A t := by
  unfold exponentialPath
  rw [RCLike.ofReal_add, add_smul]
  apply exercise_10_3_2_b
  show ((s : K) • A) * ((t : K) • A) = ((t : K) • A) * ((s : K) • A)
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]

-- PDF 88:67–69. Write the additive group of real parameters in
-- multiplicative notation to bundle the homomorphism into the units.
theorem exercise_10_3_3_b (A : EndX) :
    ∃ φ : Multiplicative ℝ →* (EndX)ˣ, ∀ t : ℝ,
      (φ (Multiplicative.ofAdd t)).val = exponentialPath A t := by
  have zero : exponentialPath A 0 = 1 := by
    rw [exponentialPath, RCLike.ofReal_zero, zero_smul]
    exact (exercise_10_3_2_c A).1
  refine ⟨{ toFun := fun t => exponentialPathUnit A t.toAdd
            map_one' := Units.ext zero
            map_mul' := fun s t => Units.ext (exponentialPathAdd A s.toAdd t.toAdd) },
    fun _ => rfl⟩

abbrev ExponentialPathHomomorphism := @exercise_10_3_3_b

end
end Zorich.MathematicalAnalysis2.Chapter10
