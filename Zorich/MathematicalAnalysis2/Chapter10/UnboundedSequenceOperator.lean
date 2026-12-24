import Zorich.MathematicalAnalysis2.Chapter10.SequenceOperator
import Zorich.MathematicalAnalysis2.Chapter10.FiniteTransformationNorm
import Mathlib.Analysis.Normed.Lp.lpSpace

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable (K : Type) [RCLike K] (p : ℝ≥0∞)

-- The space in Example 1 consists of the sequences which are
-- eventually zero. Regard each of these as an element of ℓᵖ.
def finiteSequenceInclusion : FiniteSequenceSubspace K →ₗ[K] lp (fun _ : ℕ => K) p where
  toFun x := ⟨x.val, by
    obtain ⟨N, tail⟩ := (p058_l27 K x.val).mp x.property
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    exact (Set.finite_Iio N).subset fun i nonzero => lt_of_not_ge fun large =>
      nonzero (tail i large)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteSequenceInclusion_injective : Function.Injective (finiteSequenceInclusion K p) :=
  fun _ _ same => Subtype.ext (congrArg (fun f : lp (fun _ : ℕ => K) p => (f : ℕ → K)) same)

variable [Fact (1 ≤ p)]

-- Use the induced norm only here, since it depends on the chosen exponent.
def positionWeightedNorm : ℝ≥0∞ :=
  letI := NormedAddCommGroup.induced _ _ (finiteSequenceInclusion K p)
    (finiteSequenceInclusion_injective K p)
  letI := NormedSpace.induced K _ _ (finiteSequenceInclusion K p)
  linearTransformationNorm (example_10_2_1 K).1.toLinearMap

-- PDF 70:26–30. In the numbering starting at zero, the i-th unit
-- vector is stretched by i + 1. Thus there is no finite norm.
theorem example_10_2_1_prime :
    positionWeightedNorm K p = ∞ ∧ ¬FiniteDimensional K (FiniteSequenceSubspace K) := by
  letI := NormedAddCommGroup.induced _ _ (finiteSequenceInclusion K p)
    (finiteSequenceInclusion_injective K p)
  letI := NormedSpace.induced K _ _ (finiteSequenceInclusion K p)
  let A := (example_10_2_1 K).1.toLinearMap
  let e : ℕ → FiniteSequenceSubspace K :=
    fun i => ⟨coordinateVector K i, Submodule.subset_span (Set.mem_range_self i)⟩
  have unit (i : ℕ) : ‖e i‖ = 1 := by
    change ‖finiteSequenceInclusion K p (e i)‖ = 1
    have single : finiteSequenceInclusion K p (e i) = lp.single p i (1 : K) := by
      apply lp.ext
      funext j
      change coordinateVector K i j = lp.single (E := fun _ : ℕ => K) p i 1 j
      by_cases same : j = i
      · subst j
        rw [lp.single_apply_self]
        simp [coordinateVector]
      rw [lp.single_apply_ne _ _ _ same]
      simp [coordinateVector, same]
    rw [single, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one]
  have dilates (i : ℕ) : A (e i) = ((i + 1 : ℕ) : K) • e i := by
    apply Subtype.ext
    funext j
    change ((j + 1 : ℕ) : K) * coordinateVector K i j =
      ((i + 1 : ℕ) : K) * coordinateVector K i j
    by_cases same : j = i
    · rw [same]
    simp [coordinateVector, same]
  have infinite : linearTransformationNorm A = ∞ := by
    apply top_unique
    rw [(formula_10_26 A).1.trans (formula_10_26 A).2, ← ENNReal.iSup_natCast]
    apply iSup_le
    intro i
    refine le_iSup₂_of_le (e i) (unit i) ?_
    rw [dilates, norm_smul, unit, mul_one, RCLike.norm_natCast, ENNReal.ofReal_natCast]
    exact Nat.cast_le.mpr (Nat.le_succ i)
  exact ⟨infinite, fun finite => (finiteLinearTransformationNorm A).ne infinite⟩

abbrev InfiniteNormOfPositionWeighting := @example_10_2_1_prime

-- PDF 70:21–23 refers forward to this same example.
abbrev p070_l21 := @example_10_2_1_prime
abbrev InfiniteDimensionalCounterexample := @p070_l21

end
end Zorich.MathematicalAnalysis2.Chapter10
