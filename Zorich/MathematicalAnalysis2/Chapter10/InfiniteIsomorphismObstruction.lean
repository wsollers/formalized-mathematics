import Zorich.MathematicalAnalysis2.Chapter10.NormedIsomorphisms
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.Equiv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
namespace WeightedSequences

-- Use the supremum norm on all bounded real sequences. Since ℕ
-- is discrete, bounded continuous functions are precisely such sequences.
abbrev Sequences := BoundedContinuousFunction ℕ ℝ

def weight : Sequences :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) 1 (by
      intro n
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_self zero_le_one (by simp))

def compress : Sequences →ₗ[ℝ] Sequences where
  toFun x := weight * (weight * x)
  map_add' x y := by rw [mul_add, mul_add]
  map_smul' c x := by
    ext n
    change weight n * (weight n * (c * x n)) = c * (weight n * (weight n * x n))
    ring

theorem injective : Function.Injective compress := by
  intro x y same
  ext n
  have positive : 0 < weight n := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  have equal : weight n * (weight n * x n) = weight n * (weight n * y n) :=
    congrArg (fun z : Sequences => z n) same
  exact mul_left_cancel₀ positive.ne' (mul_left_cancel₀ positive.ne' equal)

-- The sequence 1/(n+1) has only one possible preimage, namely
-- the unbounded sequence n+1.
theorem missing : weight ∉ LinearMap.range compress := by
  rintro ⟨x, same⟩
  obtain ⟨n, large⟩ := exists_nat_gt ‖x‖
  have equal : 1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * x n) = 1 / ((n : ℝ) + 1) :=
    congrArg (fun z : Sequences => z n) same
  have value : x n = (n : ℝ) + 1 := by
    field_simp at equal
    linarith
  linarith [x.apply_le_norm n]

-- Truncating this preimage gives bounded sequences. The errors
-- of their images are uniformly bounded by the first omitted weight.
def truncation (N : ℕ) : Sequences :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ => if n < N then (n : ℝ) + 1 else 0) (N : ℝ) (by
      intro n
      split
      · rename_i small
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact_mod_cast Nat.succ_le_of_lt small
      simp)

theorem approximated : weight ∈ closure (LinearMap.range compress : Set Sequences) := by
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨N, small⟩ := exists_nat_one_div_lt positive
  refine ⟨compress (truncation N), LinearMap.mem_range_self _ _, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ small
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro n
  change ‖1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) *
    (1 / ((n : ℝ) + 1) * (if n < N then (n : ℝ) + 1 else 0))‖ ≤ _
  split
  · rw [div_mul_cancel₀ _ (by positivity), mul_one, sub_self, norm_zero]
    positivity
  rename_i tail
  rw [mul_zero, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (le_of_not_gt tail)) 1)

-- Continuous linear maps are uniformly continuous by translation.
-- The two maps of an isomorphism therefore carry completeness with them.
private theorem completeTarget {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    (iso : p077_l09 ℝ E F) : CompleteSpace F := by
  obtain ⟨T, forward, backward⟩ := iso
  let L : E ≃L[ℝ] F := { T with continuous_toFun := forward, continuous_invFun := backward }
  let e : E ≃ᵤ F :=
    { T.toEquiv with
      uniformContinuous_toFun := L.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := L.symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

-- The range would then be closed in the surrounding Banach space.
theorem noIsomorphism : ¬ p077_l09 ℝ Sequences (LinearMap.range compress) := by
  intro iso
  have complete : IsComplete (LinearMap.range compress : Set Sequences) :=
    completeSpace_coe_iff_isComplete.mp (completeTarget iso)
  exact missing (closure_minimal (Set.Subset.rfl) complete.isClosed approximated)

theorem infiniteDimensions {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃ₗ[ℝ] F) (failure : ¬p077_l09 ℝ E F) :
    ¬FiniteDimensional ℝ E ∧ ¬FiniteDimensional ℝ F := by
  have infinite : ¬FiniteDimensional ℝ E := by
    intro finite
    letI := T.finiteDimensional
    exact failure (exercise_10_2_2_a ℝ E F T.finrank_eq)
  exact ⟨infinite, fun _ => infinite T.symm.finiteDimensional⟩

end WeightedSequences

open WeightedSequences

-- PDF 77:12–13. The algebraic equivalence establishes equality
-- of dimensions. Exercise 2(a) excludes finite dimension on either side.
theorem exercise_10_2_2_b :
    ∃ Y : Submodule ℝ Sequences, ¬FiniteDimensional ℝ Sequences ∧ ¬FiniteDimensional ℝ Y ∧
      Nonempty (Sequences ≃ₗ[ℝ] Y) ∧ ¬p077_l09 ℝ Sequences Y := by
  let T := LinearEquiv.ofInjective compress injective
  obtain ⟨first, second⟩ := infiniteDimensions T noIsomorphism
  exact ⟨_, first, second, ⟨T⟩, noIsomorphism⟩

abbrev AlgebraicallyEquivalentNonisomorphicNormedSpaces := exercise_10_2_2_b

end
end Zorich.MathematicalAnalysis2.Chapter10
