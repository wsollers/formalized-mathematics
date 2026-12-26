import Tao.Analysis2.Chapter04.EulerNumber
import Tao.Analysis2.Chapter04.EulerExponents
import Tao.Analysis1.Chapter06.RealPowers

/-! Proposition 4.5.4 and Exercise 4.5.3 (PDF 93–95).
Natural, integer and rational exponents, followed by rational approximation. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Tao.Analysis1.Chapter05 Tao.Analysis1.Chapter06

theorem p093_l27 : 1 < eulerNumber := exercise_4_5_1_positive zero_lt_one

abbrev EulerNumberGreaterThanOne := p093_l27

theorem proposition_4_5_4 (x : ℝ) : seriesExp x = eulerNumber ^ x := by
  obtain ⟨q,hq⟩ := RationalApproximants x
  have hc := (theorem_4_5_2_c.1.tendsto x).comp hq
  apply tendsto_nhds_unique hc
  apply ((tendsto_const_nhds (x := eulerNumber)).rpow hq (Or.inl eulerPositive.ne')).congr
  intro n
  exact (exercise_4_5_3_rational (q n)).symm

abbrev ExponentialAsEulerPower := proposition_4_5_4

theorem exercise_4_5_3 (x : ℝ) : seriesExp x = eulerNumber ^ x :=
  proposition_4_5_4 x

abbrev VerifyEulerPowerIdentity := exercise_4_5_3

end

end Tao.Analysis2.Chapter04
