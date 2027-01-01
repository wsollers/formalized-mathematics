import OSearcoid.MetricSpaces.Chapter08.Intervals
import Mathlib.Topology.Maps.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Chapter01 Chapter03 Chapter04
open scoped Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {f : X → Y} {g : Y → Z}

theorem p153_l19 : Continuous (fun x : ℝ => Real.exp (3 * x^2)) ∧
    (fun x : ℝ => Real.exp (3 * x^2)) = Real.exp ∘ (fun t => 3*t) ∘ (fun x => x^2) :=
  ⟨by fun_prop, rfl⟩
abbrev ExponentialOfAScaledSquareIsAContinuousTripleComposite := p153_l19

theorem theorem_8_5_1 (first : Continuous f) (second : Continuous g) :
    Continuous (g ∘ f) := second.comp first
abbrev CompositionPreservesContinuity := @theorem_8_5_1

theorem p153_l34_counterexample :
    ∃ (X : Type) (space : MetricSpace X) (u : X → ℝ),
      @Continuous X ℝ (underlyingTopology space) inferInstance (rationalMark ∘ u) ∧
      ¬ Continuous ((range u).restrict rationalMark) := by
  let unit := (example_1_1_7 ℝ).toSpace
  refine ⟨ℝ, unit, id, continuous_def.mpr fun _ _ =>
    ((example_4_3_6 ℝ).2.2 _).2, ?_⟩
  intro restricted
  apply question_8_4_2_real.2.2
  have relative := continuousOn_iff_continuous_restrict.mpr restricted
  rwa [range_id, continuousOn_univ] at relative
abbrev ADiscreteSourceHidesDiscontinuityOnTheEntireImage := p153_l34_counterexample

-- `quotient` added because of Errata OSearcoid-019.
theorem p153_l34_quotient (quotient : Topology.IsQuotientMap (Set.rangeFactorization f))
    (composite : Continuous (g ∘ f)) : Continuous ((range f).restrict g) :=
  (quotient.continuous_iff (g := (range f).restrict g)).mpr composite
abbrev AQuotientOntoTheImageSufficesForTheConverse := @p153_l34_quotient

def raiseZero (x : ℝ) := if x = 0 then 1 else x

theorem example_8_5_2 :
    ¬ Continuous rationalMark ∧ ¬ Continuous raiseZero ∧
    raiseZero ∘ rationalMark = (fun _ => 1) ∧ Continuous (raiseZero ∘ rationalMark) := by
  have equality : raiseZero ∘ rationalMark = (fun _ => 1) := by
    funext x
    by_cases rational : x ∈ rationalLine
    · simp [raiseZero, p302_l20.1 rational]
    simp [raiseZero, p302_l20.2 rational]
  refine ⟨question_8_4_2_real.2.2, ?_, equality, equality.symm ▸ continuous_const⟩
  intro continuous
  obtain ⟨δ, positive, near⟩ := Metric.continuousAt_iff.mp
    (continuous.continuousAt (x := 0)) (1/2) (by norm_num)
  obtain ⟨x, pos, small⟩ := exists_between (lt_min positive (show (0 : ℝ) < 1/2 by norm_num))
  have conflict := near (show dist x 0 < δ by
    simpa [Real.dist_eq, abs_of_pos pos] using (lt_min_iff.mp small).1)
  simp [Real.dist_eq, raiseZero, pos.ne', abs_lt] at conflict
  linarith [(lt_min_iff.mp small).2]
abbrev TwoDiscontinuousFactorsWithAConstantComposite := example_8_5_2

theorem theorem_8_6_1 (continuous : Continuous f) (S : Set X) : Continuous (S.restrict f) :=
  continuous.comp continuous_subtype_val
abbrev RestrictingAContinuousMapPreservesContinuity := @theorem_8_6_1

theorem p154_l26 : ContinuousOn Real.log (Ioi 0) ∧ closure (Ioi (0 : ℝ)) = Ici 0 ∧
    Tendsto Real.log (𝓝[>] 0) atBot :=
  ⟨fun x pos => (Real.continuousAt_log (ne_of_gt pos)).continuousWithinAt, closure_Ioi 0,
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ pos => ne_of_gt pos)⟩
abbrev LogarithmIsContinuousButEscapesAtTheMissingEndpoint := p154_l26

theorem p154_l30 {ι : ℝ → Y} (copy : Isometry ι) {y : Y} (outside : y ∉ range ι)
    (s : ℕ → ℝ) : ¬ Tendsto (ι ∘ s) atTop (𝓝 y) :=
  fun limit => outside (copy.isClosedEmbedding.isClosed_range.mem_of_tendsto limit
    (Eventually.of_forall fun n => mem_range_self (s n)))
abbrev RealSequencesCannotConvergeOutsideAnIsometricRealCopy := @p154_l30

theorem example_8_6_2 {ι : ℝ → Y} (copy : Isometry ι) (extension : ℝ → Y)
    (agrees : EqOn extension (ι ∘ Real.log) (Ioi 0)) :
    ¬ ContinuousWithinAt extension (Ici 0) 0 := by
  intro continuous
  have limit : Tendsto (ι ∘ Real.log) (𝓝[>] 0) (𝓝 (extension 0)) :=
    (continuous.mono Ioi_subset_Ici_self).tendsto.congr'
      (Eventually.mono self_mem_nhdsWithin fun _ member => agrees member)
  have bounded := (Metric.tendsto_nhds.mp limit 1 zero_lt_one).and
    (p154_l26.2.2.eventually (eventually_lt_atBot (-(dist (extension 0) (ι 0) + 1))))
  obtain ⟨x, near, far⟩ := bounded.exists
  have upper := dist_triangle (ι (Real.log x)) (extension 0) (ι 0)
  rw [copy.dist_eq, Real.dist_eq, sub_zero] at upper
  change dist (ι (Real.log x)) _ < _ at near
  linarith [neg_le_abs (Real.log x)]
abbrev NoContinuousLogarithmExtensionEvenIntoMetricSuperspaces := @example_8_6_2

end OSearcoid.MetricSpaces.Chapter08
