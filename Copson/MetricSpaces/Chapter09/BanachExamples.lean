import Copson.MetricSpaces.Chapter09.VectorSpaces
import Copson.MetricSpaces.Chapter07.SequenceSpaces
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter09
open Chapter02 Chapter04

theorem p143_l22 : IsBanach ℂ ℂ := Chapter04.p061_l19_b
abbrev ComplexPlaneIsBanach := p143_l22

variable {K : Type*} [RCLike K]

abbrev p143_l24 (K : Type*) [RCLike K] := Chapter01.Sequence K
abbrev ScalarSequences := p143_l24

abbrev p143_l25 (K : Type*) [RCLike K] : Module K (ScalarSequences K) := inferInstance
abbrev ScalarSequenceVectorStructure := p143_l25

theorem p143_l26 (x y : ScalarSequences K) (index : ℕ) :
    (x + y) index = x index + y index := rfl
abbrev AddScalarSequences := @p143_l26

theorem p143_l27 (scalar : K) (x : ScalarSequences K) (index : ℕ) :
    (scalar • x) index = scalar * x index := rfl
abbrev ScaleScalarSequences := @p143_l27

theorem p143_l28 (K : Type*) [RCLike K] (index : ℕ) : (0 : ScalarSequences K) index = 0 := rfl
abbrev ZeroSequenceCoordinates := p143_l28

abbrev p143_l30 := @Chapter02.p032_l24_b
abbrev BoundedSequenceMembership := @p143_l30

theorem p143_l30_b (K : Type*) [RCLike K] :
    IsBanach K (BoundedSequences K) ∧ ∀ x : BoundedSequences K, ‖x‖ = ⨆ i, ‖x i‖ :=
  ⟨Chapter07.p092_l26_b K, lp.norm_eq_ciSup⟩
abbrev BoundedSequencesAreBanach := p143_l30_b

abbrev p144_l02 := @Chapter07.p092_l27
abbrev PowerSequenceMembership := @p144_l02

theorem p144_l03_counterexample :
    ∃ x : SquareSequences ℝ, ¬ Summable (fun i => ‖x i‖) := by
  refine ⟨harmonicVector, fun converges => ?_⟩
  have impossible : (1 : ℝ) < 1 := by
    apply (Real.summable_one_div_nat_add_rpow 1 1).mp
    simpa [harmonicVector, Real.norm_eq_abs, abs_div] using converges
  exact lt_irrefl _ impossible
abbrev SquareSummableNeedNotBeAbsolutelySummable := p144_l03_counterexample

theorem p144_l03_scaling :
    ∃ x : SquareSequences ℝ, HasSum (fun i => ‖x i‖) 1 ∧
      HasSum (fun i => ‖((4 : ℝ) • x) i‖) 4 ∧
      Real.sqrt 4 ≠ ‖(4 : ℝ)‖ * Real.sqrt 1 := by
  let unitVector : SquareSequences ℝ := lp.single 2 0 (1 : ℝ)
  refine ⟨unitVector, ?_, ?_, ?_⟩
  · convert! hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext index
    by_cases first : index = 0 <;> simp [unitVector, Pi.single_apply, first]
  · convert! hasSum_ite_eq (0 : ℕ) (4 : ℝ) using 1
    funext index
    by_cases first : index = 0 <;>
      norm_num [unitVector, lp.coeFn_smul, Pi.single_apply, first, Real.norm_eq_abs]
  · intro equal
    have squared := congrArg (fun length : ℝ => length ^ 2) equal
    norm_num [Real.sq_sqrt, Real.norm_eq_abs] at squared
abbrev UnpoweredSumRootFailsScaling := p144_l03_scaling

-- Exponent `p` inside the sum because of Errata Copson-056.
theorem p144_l03_corrected (K : Type*) [RCLike K] (p : ℝ) (exponent : 1 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal exponent⟩
    IsBanach K (PowerSequences K p) ∧
      ∀ x : PowerSequences K p, ‖x‖ = (∑' i, ‖x i‖ ^ p) ^ (1 / p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal exponent⟩
  refine ⟨inferInstance, fun x => ?_⟩
  have realPower := ENNReal.toReal_ofReal (zero_le_one.trans exponent)
  have positive : 0 < (ENNReal.ofReal p).toReal := by rw [realPower]; linarith
  rw [lp.norm_eq_tsum_rpow positive, realPower]
abbrev PowerSumBanachNorm := p144_l03_corrected

theorem p144_l05 {a b : ℝ} (scalar : K) (f g : C(Icc a b, K)) (point : Icc a b) :
    (f + g) point = f point + g point ∧ (0 : C(Icc a b, K)) point = 0 ∧
      (scalar • f) point = scalar * f point := ⟨rfl, rfl, rfl⟩
abbrev ContinuousTraceOperations := @p144_l05

theorem p144_l07 {a b : ℝ} (f : C(Icc a b, K)) : ‖f‖ = ⨆ point, ‖f point‖ :=
  ContinuousMap.norm_eq_iSup_norm f
abbrev UniformNormOfTrace := @p144_l07

theorem p144_l09 (K : Type*) [RCLike K] (a b : ℝ) :
    IsBanach K C(Icc a b, K) := inferInstance
abbrev ContinuousTracesAreBanach := p144_l09

end Copson.MetricSpaces.Chapter09
