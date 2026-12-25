import Tao.Analysis2.Chapter04.PowerSeriesRadius
import Mathlib.Analysis.SpecificLimits.Normed

/-! Example 4.1.5(a) (PDF 80). For the coefficients n(−2)ⁿ
the positive-degree roots are twice the nth roots of n. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology
open scoped ENNReal

lemma coefficientRootAt (c : ℕ → ℝ) (i : ℕ) :
    coefficientRoots c i = |c (i+1)| ^ (((i+1 : ℕ) : ℝ)⁻¹) := by
  rw [coefficientRoots, Nat.add_comm 1 i]

/-- For a convergent sequence, the infimum of the tail suprema
agrees with the ordinary limit. -/
lemma rootUpperLimitOfTendsto {u : ℕ → ℝ} {L : ℝ} (limit : Tendsto u atTop (𝓝 L)) :
    rootUpperLimit u = (L : EReal) := by
  apply le_antisymm
  · by_contra! larger
    obtain ⟨r, above, below⟩ := EReal.exists_between_coe_real larger
    obtain ⟨N, bound⟩ := eventually_atTop.1
      (limit.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp above)))
    apply below.not_ge
    apply iInf_le_of_le N
    exact iSup_le fun i => iSup_le fun hi => EReal.coe_le_coe_iff.mpr (bound i hi).le
  · by_contra! smaller
    obtain ⟨r, above, below⟩ := EReal.exists_between_coe_real smaller
    apply above.not_ge
    apply le_iInf
    intro N
    obtain ⟨i, hi, bound⟩ := ((eventually_ge_atTop N).and
      (limit.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mp below)))).exists
    exact le_iSup_of_le i (le_iSup_of_le hi (EReal.coe_le_coe_iff.mpr bound.le))

/-- For ε > 0, eventually 1 ≤ n < (1+ε)ⁿ. Take positive nth roots. -/
theorem indexRootLimit :
    Tendsto (fun i : ℕ => ((i+1 : ℕ) : ℝ) ^ (((i+1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have small : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have decay := (tendsto_self_mul_const_pow_of_lt_one (by positivity) small).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [decay.eventually (gt_mem_nhds zero_lt_one)] with i bound
  change ((i+1 : ℕ) : ℝ) * ((1+ε)⁻¹)^(i+1) < 1 at bound
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul] at bound
  have lower : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have upper := Real.rpow_lt_rpow (by positivity) bound
    (show 0 < ((i+1 : ℕ) : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero i)] at upper
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow lower (by positivity)))]
  linarith only [upper]

theorem example_4_1_5_a :
    rootUpperLimit (coefficientRoots (fun n => n*(-2:ℝ)^n)) = ((2:ℝ):EReal) ∧
    Radius (fun n => n*(-2:ℝ)^n) = 1/2 := by
  have limit : Tendsto (coefficientRoots (fun n => n*(-2:ℝ)^n)) atTop (𝓝 2) := by
    have twice := indexRootLimit.mul_const 2
    rw [one_mul] at twice
    apply twice.congr
    intro i
    rw [coefficientRootAt, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) (Nat.succ_ne_zero i)]
    norm_num
  have growth := rootUpperLimitOfTendsto limit
  refine ⟨growth, ?_⟩
  rw [Radius, definition_4_1_3, growth]
  norm_num [one_div]

abbrev RadiusOneHalf := example_4_1_5_a

end

end Tao.Analysis2.Chapter04
