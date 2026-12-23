import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Perron
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Transfer
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Bornology InnerProductSpace MeasureTheory
open scoped Topology ENNReal
open CompactlySupported CompactlySupportedContinuousMap
namespace HarmonicMeasure
variable {U : Set ℂ} {p z : ℂ}
/-- The boundary regularity needed in the construction is the existence
of subharmonic barriers for each continuous boundary datum. -/
def RegularBoundary (U : Set ℂ) : Prop :=
  ∀ g : ℂ → ℝ, ContinuousOn g (frontier U) → Perron.Barriers U g

abbrev Datum (U : Set ℂ) := C_c(↥(frontier U), ℝ)

open scoped Classical in
def boundaryData (f : Datum U) (w : ℂ) : ℝ :=
  if hw : w ∈ frontier U then f ⟨w, hw⟩ else 0

lemma traceValue (f : Datum U) (w : ℂ) (hw : w ∈ frontier U) :
    boundaryData f w = f ⟨w, hw⟩ := by simp [boundaryData, hw]

lemma continuousData (f : Datum U) : ContinuousOn (boundaryData f) (frontier U) := by
  rw [continuousOn_iff_continuous_restrict]
  convert f.continuous using 1
  ext w
  exact traceValue _ _ w.property

def solution (f : Datum U) : ℂ → ℝ := Perron.envelope U (boundaryData f)

variable (o : IsOpen U) (b : IsBounded U) (regular : RegularBoundary U)
include o b regular

lemma solves (f : Datum U) : Dirichlet U (boundaryData f) (solution f) :=
  (p194_l14 o b (continuousData f) (regular _ (continuousData f))
    (regular _ (continuousData f).neg)).1

lemma nonnegative (f : Datum U) (hf : 0 ≤ f) : positiveClass U (solution f) := by
  obtain ⟨_, cont, harm, edge⟩ := solves o b regular f
  refine ⟨harm, fun w hw => WithBot.coe_le_coe.mp (exercise_7_4_7 o b
    (finiteUSC continuousOn_const.upperSemicontinuousOn) (p190_l79 o (hc 0))
    cont harm ?_ w (subset_closure hw))⟩
  intro z hz
  rw [edge hz, traceValue _ _ hz, WithBot.coe_le_coe]
  exact hf ⟨z, hz⟩

/-- Evaluate the solution at an interior point. Linearity follows from
uniqueness for the Dirichlet problem and positivity from comparison. -/
def evaluate (z : U) : Datum U →ₚ[ℝ] ℝ := by
  refine PositiveLinearMap.mk₀
    { toFun := fun g => solution g z
      map_add' := ?_
      map_smul' := ?_ } (fun f hf => (nonnegative o b regular f hf).2 _ z.property)
  · intro f g
    obtain ⟨_, cf, hf, ef⟩ := solves o b regular f
    obtain ⟨_, cg, hg, eg⟩ := solves o b regular g
    obtain ⟨_, c, h, e⟩ := solves o b regular (f + g)
    apply proposition_7_2_1 o b c h (cf.add cg) (hf.add hg) _ (subset_closure z.property)
    intro w hw
    rw [Pi.add_apply, e hw, ef hw, eg hw, traceValue _ _ hw, traceValue _ _ hw,
      traceValue _ _ hw]
    rfl
  · intro c f
    obtain ⟨_, cf, hf, ef⟩ := solves o b regular f
    obtain ⟨_, ck, hk, ek⟩ := solves o b regular (c • f)
    apply proposition_7_2_1 o b ck hk (cf.const_smul c) hf.const_smul _ (subset_closure z.property)
    intro w hw
    rw [Pi.smul_apply, ek hw, ef hw, traceValue _ _ hw, traceValue _ _ hw]
    rfl

variable [CompactSpace (↥(frontier U))]

def distribution (z : U) : Measure (↥(frontier U)) :=
  RealRMK.rieszMeasure (evaluate o b regular z)

instance finiteDistribution (z : U) : IsFiniteMeasure (distribution o b regular z) := by
  unfold distribution
  infer_instance

lemma formula (z : U) (f : Datum U) :
    ∫ y, f y ∂distribution o b regular z = solution f z :=
  RealRMK.integral_rieszMeasure (evaluate o b regular z) f

/-- A Harnack bound for every positive boundary datum orders the measures.
Represent the positive difference itself so that uniqueness applies to all
real continuous functions, without any sign restriction. -/
lemma dominated (connected : IsConnected U) (z p : U) :
    distribution o b regular z ≪ distribution o b regular p := by
  obtain ⟨C, positive, harnack⟩ := corollary_7_2_8 o connected
    (show ({z.val, p.val} : Set ℂ) ⊆ U from insert_subset z.property
      (singleton_subset_iff.mpr p.property)) ((isCompact_singleton (x := p.val)).insert _)
  let D : Datum U →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (C • (evaluate o b regular p).toLinearMap - (evaluate o b regular z).toLinearMap)
    (fun f hf => sub_nonneg.mpr (harnack _ (nonnegative o b regular f hf)
      _ (mem_insert _ _) _ (mem_insert_of_mem _ (mem_singleton _))))
  let μ := distribution o b regular z
  let ν := distribution o b regular p
  haveI : μ.Regular := by unfold μ distribution; infer_instance
  haveI : ν.Regular := by unfold ν distribution; infer_instance
  haveI : IsFiniteMeasure (ENNReal.ofReal C • ν) := by
    exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  have eq : μ + RealRMK.rieszMeasure D = ENNReal.ofReal C • ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_add_measure f.integrable f.integrable, integral_smul_measure,
      RealRMK.integral_rieszMeasure, ENNReal.toReal_ofReal positive.le,
      show ∫ y, f y ∂μ = solution f z from formula o b regular z f,
      show ∫ y, f y ∂ν = solution f p from formula o b regular p f]
    change solution f z + (C * solution f p - solution f z) = C * solution f p
    ring
  apply Measure.AbsolutelyContinuous.mk
  intro s _ null
  have both := congrArg (fun m : Measure (↥(frontier U)) => m s) eq
  change ν s = 0 at null
  simp only [Measure.add_apply, Measure.smul_apply, null, smul_zero] at both
  exact nonpos_iff_eq_zero.mp (le_trans (le_add_right le_rfl) both.le)

lemma mass (z : U) : distribution o b regular z univ = 1 := by
  let one : Datum U :=
    ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨_, cont, harm, edge⟩ := solves o b regular one
  have unique : solution one z = 1 :=
    proposition_7_2_1 o b cont harm continuousOn_const (hc 1)
      (fun w hw => (edge hw).trans (traceValue one w hw)) (subset_closure z.property)
  have integral : (∫ _ : ↥(frontier U), (1 : ℝ) ∂distribution o b regular z) = 1 :=
    (formula o b regular z one).trans unique
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at integral
  exact (ENNReal.toReal_eq_one_iff _).mp integral

end HarmonicMeasure

open HarmonicMeasure

/-- The domain-dependent kernel, with harmonic measure at a fixed interior
point as reference measure. The density is determined almost everywhere
for each evaluation point. -/
theorem p175_l15 {U : Set ℂ} (o : IsOpen U) (bounded : IsBounded U)
    (connected : IsConnected U) (regular : RegularBoundary U) (p : U) :
    ∃ (μ : Measure (↥(frontier U))) (P : U → ↥(frontier U) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ z : U, Measurable (P z) ∧ (∀ y, 0 ≤ P z y) ∧ ∫ y, P z y ∂μ = 1) ∧
      ∀ f : ℂ → ℝ, ContinuousOn f (frontier U) →
        ∃ u, Dirichlet U f u ∧ ∀ z : U, Integrable (fun y => P z y * f y) μ ∧
          u z = ∫ y, P z y * f y ∂μ := by
  haveI : CompactSpace (↥(frontier U)) := isCompact_iff_compactSpace.mp
    (bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  let ν := distribution o bounded regular
  let μ := ν p
  let P (z : U) (y : ↥(frontier U)) := ((ν z).rnDeriv μ y).toReal
  have absolute (z : U) : ν z ≪ μ := dominated o bounded regular connected z p
  refine ⟨μ, P, ⟨mass o bounded regular p⟩, ?_, ?_⟩
  · intro z
    refine ⟨((ν z).measurable_rnDeriv μ).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩
    have h := integral_toReal_rnDeriv_mul (absolute z) (f := fun _ => 1)
    simpa [P, ν, Measure.real, mass o bounded regular z] using h
  intro f cont
  let g : Datum U := ⟨⟨(frontier U).restrict f, continuousOn_iff_continuous_restrict.mp cont⟩,
    HasCompactSupport.of_compactSpace _⟩
  obtain ⟨_, c, h, e⟩ := solves o bounded regular g
  refine ⟨solution g, ⟨cont, c, h, fun y hy => (e hy).trans (traceValue g y hy)⟩, fun z => ?_⟩
  exact ⟨(integrable_toReal_rnDeriv_mul_iff (absolute z) (f := ⇑g)).mpr g.integrable,
    ((integral_toReal_rnDeriv_mul (absolute z) (f := ⇑g)).trans
      (formula o bounded regular z g)).symm⟩

abbrev PoissonKernelOnRegularDomain := @p175_l15


open Chapter02 Complex
open scoped Real

/-- For a regular conformal parametrization use arclength instead.
The boundary speed cancels the denominator in the transformed kernel. -/
theorem arclengthPoissonFormula {U : Set ℂ} {F G : ℂ → ℂ} (o : IsOpen U)
    (d : Holomorphic F U) (c : ContinuousOn F (closure U)) (m : MapsTo F U (ball 0 1))
    (M : MapsTo F (closure U) (closedBall 0 1)) (a : MapsTo F (frontier U) (sphere 0 1))
    (b : MapsTo G (sphere 0 1) (frontier U)) (e : LeftInvOn G F (frontier U))
    (i : LeftInvOn F G (sphere 0 1))
    (smooth : ∀ w ∈ sphere (0 : ℂ) 1, DifferentiableAt ℂ G w)
    (regular : ∀ w ∈ sphere (0 : ℂ) 1, deriv G w ≠ 0) :
    let γ := G ∘ circleMap 0 1
    let P := fun z y => (2 * π)⁻¹ * poissonKernel 0 (F z) (F y) / ‖deriv G (F y)‖
    ∀ f : ℂ → ℝ, ContinuousOn f (frontier U) →
      ∃ u, Dirichlet U f u ∧ ∀ z ∈ U,
        u z = ∫ t in -π..π, P z (γ t) * f (γ t) * ‖deriv γ t‖ := by
  intro γ P f data
  have cont : ContinuousOn G (sphere 0 1) :=
    fun w hw => (smooth w hw).continuousAt.continuousWithinAt
  refine ⟨_, p194_l19 o d c m M a cont b e data, fun z hz => ?_⟩
  rw [Function.comp_apply, extension, if_pos (m hz), symmetricAverage, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have unit := circleMap_mem_sphere (0 : ℂ) zero_le_one t
  have speed : ‖deriv γ t‖ = ‖deriv G (circleMap 0 1 t)‖ := by
    rw [show deriv γ t = _ from ((smooth _ unit).hasDerivAt.scomp t
      (hasDerivAt_circleMap 0 1 t)).deriv]
    simp [smul_eq_mul, norm_circleMap_zero]
  simp only [speed]
  simp only [P, γ, Function.comp_apply, smul_eq_mul, Pi.mul_apply, i unit]
  have positive := norm_ne_zero_iff.mpr (regular _ unit)
  field_simp

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
