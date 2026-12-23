import Wilansky.TopologyForAnalysis.Chapter03.SequentialSpaces
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Filter Topology MeasureTheory Chapter02

-- Any finite measure space, in particular the unit interval with its length measure.
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
abbrev MeasurableReal (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}

def aeRule (u : Sequence (MeasurableReal Ω)) (f : MeasurableReal Ω) :=
  ∀ᵐ x ∂μ, Tendsto (fun n => (u n).val x) atTop (𝓝 (f.val x))

def measureRule (u : Sequence (MeasurableReal Ω)) (f : MeasurableReal Ω) :=
  TendstoInMeasure μ (fun n => (u n).val) atTop f.val

theorem aeSubsequence : SubsequenceLaw (aeRule μ) :=
  fun _ _ limit _ increasing => limit.mono fun _ pointwise => pointwise.comp increasing.tendsto_atTop

theorem measureSubsequence : SubsequenceLaw (measureRule μ) := by
  intro u f limit φ increasing
  exact TendstoInMeasure.comp (f := fun n => (u n).val) (ns := φ) limit increasing.tendsto_atTop

theorem problem_3_1_207_a {u : Sequence (MeasurableReal Ω)} {f : MeasurableReal Ω}
    (limit : aeRule μ u f) : measureRule μ u f :=
  tendstoInMeasure_of_tendsto_ae (fun n => (u n).property.aestronglyMeasurable) limit
abbrev AlmostEverywhereImpliesInMeasure := @problem_3_1_207_a

theorem problem_3_1_207_b {u : Sequence (MeasurableReal Ω)} {f : MeasurableReal Ω}
    (limit : measureRule μ u f) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ aeRule μ (u ∘ φ) f :=
  TendstoInMeasure.exists_seq_tendsto_ae limit
abbrev InMeasureHasAlmostEverywhereSubsequence := @problem_3_1_207_b

theorem problem_3_1_207_c :
    RuleTopology (aeRule μ) (aeSubsequence μ) = RuleTopology (measureRule μ) (measureSubsequence μ) := by
  apply TopologicalSpace.ext_iff.2
  intro U
  change RuleClosed (aeRule μ) Uᶜ ↔ RuleClosed (measureRule μ) Uᶜ
  constructor
  · intro closed u f inside limit
    obtain ⟨φ,_,pointwise⟩ := problem_3_1_207_b μ limit
    exact closed (u ∘ φ) f (fun n => inside _) pointwise
  · exact fun closed u f inside limit => closed u f inside (problem_3_1_207_a μ limit)
abbrev MeasureAndAlmostEverywhereTopologiesCoincide := @problem_3_1_207_c

theorem measureFailure : HereditaryFailure (measureRule μ) := by
  intro u f failure
  unfold measureRule at failure
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n => (u n).property.aestronglyMeasurable)] at failure
  obtain ⟨φ, failureAlong⟩ := not_forall.mp failure
  have increasing : StrictMono φ := by
    by_contra notIncreasing
    exact failureAlong fun strict => (notIncreasing strict).elim
  refine ⟨φ,increasing,fun ψ later limit => ?_⟩
  obtain ⟨ρ,strict,pointwise⟩ := problem_3_1_207_b μ limit
  exact failureAlong fun _ => ⟨ψ ∘ ρ, later.comp strict, pointwise⟩

theorem measureDiagonal : DiagonalLaw (measureRule μ) := by
  intro rows centers f each outer
  obtain ⟨steps,inc,bounds⟩ := extraction_forall_of_eventually (fun n =>
    ((tendstoInMeasure_iff_measureReal_norm.1 (each n)) _ (reciprocalPositive n)).eventually
      (gt_mem_nhds (reciprocalPositive n)))
  let errors := fun n x => (rows n (steps n)).val x - (centers n).val x
  have small : TendstoInMeasure μ errors atTop (fun _ => 0) := by
    apply tendstoInMeasure_iff_measureReal_norm.2
    intro ε positive
    obtain ⟨start,below⟩ := smallReciprocal positive
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto reciprocal atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [eventually_ge_atTop start] with n late
    refine le_trans (measureReal_mono ?_) (bounds n).le
    intro x outside
    change ε ≤ ‖errors n x - 0‖ at outside
    rw [sub_zero] at outside
    exact ((reciprocalDecreases.antitone late).trans below.le).trans outside
  obtain ⟨φ,increasing,errorsVanish⟩ := small.exists_seq_tendsto_ae
  obtain ⟨ψ,later,centerLimit⟩ := problem_3_1_207_b μ (measureSubsequence μ _ _ outer φ increasing)
  refine ⟨φ ∘ ψ,steps ∘ (φ ∘ ψ),increasing.comp later,inc.comp (increasing.comp later),
    problem_3_1_207_a μ ?_⟩
  filter_upwards [errorsVanish,centerLimit] with x vanish limit
  simpa only [Function.comp_apply,errors,sub_add_cancel,zero_add] using
    (vanish.comp later.tendsto_atTop).add limit

theorem problem_3_1_207_d (u : Sequence (MeasurableReal Ω)) (f : MeasurableReal Ω) :
    Tendsto u atTop (@nhds _ (RuleTopology (aeRule μ) (aeSubsequence μ)) f) ↔ measureRule μ u f := by
  rw [problem_3_1_207_c]
  apply problem_3_1_206 _ (measureSubsequence μ) (measureDiagonal μ) (measureFailure μ)
  exact fun g => problem_3_1_207_a μ (Eventually.of_forall fun _ => tendsto_const_nhds)
abbrev RecoveredLimitsAreInMeasure := @problem_3_1_207_d

end Wilansky.TopologyForAnalysis.Chapter03
