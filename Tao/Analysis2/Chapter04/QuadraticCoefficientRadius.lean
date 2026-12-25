import Tao.Analysis2.Chapter04.LinearCoefficientRadius

/-! Example 4.1.5(b,c) (PDF 80). At positive degrees the roots of
q raised to the square of the degree are ordinary powers of q. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology
open scoped ENNReal

theorem quadraticPowerRoots {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    coefficientRoots (fun n => q^(n^2)) i = q^(i+1) := by
  rw [coefficientRootAt, abs_of_nonneg (pow_nonneg hq _), sq, pow_mul,
    Real.pow_rpow_inv_natCast (pow_nonneg hq _) (Nat.succ_ne_zero i)]

/-- Each tail exceeds every finite bound. -/
lemma rootUpperLimitOfTendstoTop {u : ℕ → ℝ} (grows : Tendsto u atTop atTop) :
    rootUpperLimit u = ⊤ := by
  apply top_unique
  apply le_iInf
  intro N
  by_contra! finite
  obtain ⟨r, above, _⟩ := EReal.exists_between_coe_real finite
  obtain ⟨i, hi, large⟩ :=
    ((eventually_ge_atTop N).and (grows.eventually (eventually_ge_atTop r))).exists
  apply above.not_ge
  exact le_iSup_of_le i (le_iSup_of_le hi (EReal.coe_le_coe_iff.mpr large))

theorem example_4_1_5_b :
    rootUpperLimit (coefficientRoots (fun n => (2:ℝ)^(n^2))) = ⊤ ∧
    Radius (fun n => (2:ℝ)^(n^2)) = 0 := by
  have grows : Tendsto (coefficientRoots (fun n => (2:ℝ)^(n^2))) atTop atTop := by
    have powers := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    exact powers.congr fun i => (quadraticPowerRoots (by norm_num : (0:ℝ) ≤ 2) i).symm
  have infinite := rootUpperLimitOfTendstoTop grows
  exact ⟨infinite, (p080_l04 _).2 infinite⟩

abbrev ZeroRadius := example_4_1_5_b

theorem example_4_1_5_c :
    rootUpperLimit (coefficientRoots (fun n => (2:ℝ)⁻¹^(n^2))) = 0 ∧
    Radius (fun n => (2:ℝ)⁻¹^(n^2)) = ∞ := by
  have decay : Tendsto (coefficientRoots (fun n => (2:ℝ)⁻¹^(n^2))) atTop (𝓝 0) := by
    have powers := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact powers.congr fun i => (quadraticPowerRoots (by norm_num : (0:ℝ) ≤ 2⁻¹) i).symm
  have zeroGrowth := (rootUpperLimitOfTendsto decay).trans EReal.coe_zero
  exact ⟨zeroGrowth, (p080_l04 _).1 zeroGrowth⟩

abbrev InfiniteRadius := example_4_1_5_c

/-! The range of the root growth and of the radius in Remark 4.1.4. -/

theorem rootsOfPowers {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    coefficientRoots (fun n => q^n) i = q := by
  rw [coefficientRootAt, abs_of_nonneg (pow_nonneg hq _),
    Real.pow_rpow_inv_natCast hq (Nat.succ_ne_zero i)]

theorem remark_4_1_4_range (r : ℝ≥0∞) :
    ∃ c, (rootUpperLimit (coefficientRoots c)).toENNReal = r ∧ Radius c = r⁻¹ := by
  suffices growth : ∃ c, (rootUpperLimit (coefficientRoots c)).toENNReal = r by
    obtain ⟨c, value⟩ := growth
    exact ⟨c, value, congrArg (·⁻¹) value⟩
  by_cases infinite : r = ∞
  · refine ⟨fun n => (2:ℝ)^(n^2), ?_⟩
    rw [example_4_1_5_b.1, EReal.toENNReal_top, infinite]
  · refine ⟨fun n => r.toReal^n, ?_⟩
    have constant : Tendsto (coefficientRoots (fun n => r.toReal^n)) atTop (𝓝 r.toReal) :=
      tendsto_const_nhds.congr fun i => (rootsOfPowers ENNReal.toReal_nonneg i).symm
    rw [rootUpperLimitOfTendsto constant, EReal.real_coe_toENNReal, ENNReal.ofReal_toReal infinite]

abbrev EveryRootGrowthAndRadius := remark_4_1_4_range

end

end Tao.Analysis2.Chapter04
