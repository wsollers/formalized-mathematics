import Tao.Analysis1.Chapter05.RationalPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UniformSpace.AbstractCompletion
import Mathlib.Topology.UniformSpace.Real

/-! Comparisons with later notions. These facts are not inputs to the constructions. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Filter
open scoped Topology

-- 112:43-46 With the usual embedding, the constructed real space is a completion of the rationals.
def p112_l46 : AbstractCompletion ℚ where
  space := ℝ
  coe := (↑)
  uniformStruct := inferInstance
  complete := Real.instCompleteSpace
  separation := inferInstance
  isUniformInducing := Rat.isUniformEmbedding_coe_real.isUniformInducing
  dense := Rat.denseRange_cast

abbrev RealCompletion := p112_l46

-- 113:32-35 The decimal truncations converge to the positive square root and the mesh to zero.
theorem p113_l33 :
    Tendsto (fun i => (decimal i:ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun i => (mesh i:ℝ)) atTop (𝓝 0) := by
  rw [← DecimalRoot.1,← ShrinkingClass.2]
  exact ⟨FormalLimitConverges _,FormalLimitConverges _⟩

abbrev TwoOpeningLimits := p113_l33

-- 114:16-19 After one exceptional value the stream converges to zero.
theorem p114_l19 : Tendsto spike atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun e he => ⟨1,fun i hi => ?_⟩
  simpa [spike,show i ≠ 0 by omega] using he

abbrev SpikeLimit := p114_l19

-- 139:37-37 The degree-two cut agrees with the ordinary square root.
theorem definition_5_6_4_square (x : ℝ) (hx : 0 ≤ x) :
    RootOf x hx 2 (by decide) = Real.sqrt x :=
  (IdentifyRoot x _ hx (Real.sqrt_nonneg x) 2 (by decide) (Real.sq_sqrt hx)).symm

abbrev OrdinarySquareRoot := definition_5_6_4_square

-- 139:38-41 A complex root exists even for a negative radicand; the real definition stays restricted.
theorem p139_l38 (x : ℝ) (_hx : x < 0) (n : ℕ) (hn : 0<n) :
    ∃ z : ℂ, z^n = (x:ℂ) := ⟨_,Complex.cpow_nat_inv_pow (x:ℂ) hn.ne'⟩

abbrev ComplexRootPreview := p139_l38

-- 139:33-37 Compare the order construction with analytic powers at reciprocal degrees.
theorem definition_5_6_4_rpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    RootOf x hx n hn = x ^ (n⁻¹ : ℝ) :=
  (IdentifyRoot x _ hx (Real.rpow_nonneg hx _) n hn (Real.rpow_inv_natCast_pow hx hn.ne')).symm

abbrev RootPowerBridge := definition_5_6_4_rpow

-- 141:37-40 On positive bases the rational construction agrees with real powers at embedded exponents.
theorem definition_5_6_7_rpow (x : ℝ) (hx : 0<x) (q : ℚ) :
    RationalPower x hx q = x ^ (q:ℝ) := by
  have H : (q.den:ℝ)⁻¹ * (q.num:ℝ) = q := by
    rw [mul_comm,← div_eq_mul_inv]
    exact_mod_cast (RationalPresentation q).2
  unfold RationalPower definition_5_6_7 FractionPower definition_5_6_7_fraction
  rw [RootPowerBridge,← Real.rpow_mul_intCast hx.le,H]

abbrev RationalPowerBridge := definition_5_6_7_rpow

end Tao.Analysis1.Chapter05
