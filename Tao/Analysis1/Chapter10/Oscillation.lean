import Tao.Analysis1.Chapter10.Quotients
import Tao.Analysis1.Chapter01.LHopital

noncomputable section
namespace Tao.Analysis1.Chapter10
open Chapter01 Chapter09 Real Filter Set
open scoped Topology

-- 283:20-21. Chapter 1 first changes the denominator, then tests a converse.
theorem exercise_10_5_2_affine :
    (fun t : ℝ => 1+t) 0 ≠ 0 ∧
    Tendsto (fun t : ℝ => t/(1+t)) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => deriv (fun s : ℝ => s) t / deriv (fun s : ℝ => 1+s) t)
      (𝓝[≠] 0) (𝓝 1) :=
  ⟨by norm_num,example_1_2_12_affine.2.2.2.1,example_1_2_12_affine.2.2.2.2.2⟩
abbrev AffineFailsCommonZero := exercise_10_5_2_affine

theorem exercise_10_5_2_first :
    OscillatoryNumerator 0 = 0 ∧ HasSlope univ OscillatoryNumerator 0 0 ∧
    HasSlope univ id 0 1 ∧
    ∃ d : ℝ, 0 < d ∧ (∀ t ∈ (univ ∩ Ioo (0-d) (0+d)) \ {0}, id t ≠ 0) ∧
      HasValue ((univ ∩ Ioo (0-d) (0+d)) \ {0}) (fun t => OscillatoryNumerator t/t) 0 0 := by
  have z : OscillatoryNumerator 0 = 0 := by simp [OscillatoryNumerator,example_1_2_12_numerator]
  have d : HasSlope univ OscillatoryNumerator 0 0 := by
    refine ⟨mem_univ _,(definition_9_3_6_iff (punctureAdheres _)).mpr ?_⟩
    simpa only [z,sub_zero,sdiff_eq,univ_inter] using example_1_2_12.2.1
  have e : HasSlope univ id 0 1 := wholeD.mpr (hasDerivAt_id _)
  exact ⟨z,d,e,by simpa using proposition_10_5_1 d e z rfl one_ne_zero⟩
abbrev OscillationAgreesAtCenter := exercise_10_5_2_first

-- The earlier two-sided divergence alone would not exclude a right limit.
private theorem rightCos :
    ¬Tendsto (fun t : ℝ => cos ((t^4)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have t : Tendsto (fun j : ℕ => (j:ℝ)*(2*π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have r := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp t)
  have v := h.comp (tendsto_inv_atTop_nhdsGT_zero.comp r)
  have w : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    apply v.congr
    intro j
    have e : (√(√((j:ℝ)*(2*π))))^4 = (j:ℝ)*(2*π) := by
      rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    simp only [Function.comp_apply,inv_pow,inv_inv,e,Real.cos_nat_mul_two_pi]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds w)

theorem exercise_10_5_2_second (b : ℝ) (p : 0 < b) :
    (∀ t ∈ Icc 0 b, HasSlope (Icc 0 b) OscillatoryNumerator t (deriv OscillatoryNumerator t) ∧
      HasSlope (Icc 0 b) id t 1 ∧ (1:ℝ) ≠ 0) ∧
    ∀ L, ¬HasValue (Ioc 0 b) (fun t => deriv OscillatoryNumerator t/1) 0 L := by
  constructor
  · intro t m
    have c := closedCluster p m
    have d : HasSlope univ OscillatoryNumerator t (deriv OscillatoryNumerator t) := by
      rcases eq_or_ne t 0 with e|e
      · subst t
        have k := exercise_10_5_2_first.2.1
        rw [(wholeD.mp k).deriv]
        exact k
      · rw [(example_1_2_12_derivative t e).deriv]
        exact wholeD.mpr (example_1_2_12_derivative t e)
    exact ⟨exercise_10_1_1 d (subset_univ _) m c,theorem_10_1_13_b m c (fun _ _ => rfl),one_ne_zero⟩
  · intro L h
    have d := valueT h
    rw [nhdsWithin_Ioc_eq_nhdsGT p] at d
    have u := example_1_2_12_squeeze.2.1.mono_left (nhdsGT_le_nhdsNE 0)
    have v := example_1_2_12_squeeze.2.2.2.mono_left (nhdsGT_le_nhdsNE 0)
    have k := ((v.pow 3).div_const 4).mul (u.sub d)
    rw [zero_pow (by decide : (3:ℕ) ≠ 0),zero_div,zero_mul] at k
    apply rightCos
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with t m
    have n : t ≠ 0 := ne_of_gt m
    rw [(example_1_2_12_derivative t n).deriv]
    field_simp <;> ring
abbrev OscillationFailsRightRatioHypothesis := exercise_10_5_2_second

end Tao.Analysis1.Chapter10
