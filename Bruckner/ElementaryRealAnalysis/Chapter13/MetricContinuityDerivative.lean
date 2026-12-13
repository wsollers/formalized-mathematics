import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceDerivatives
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples

/-! Examples 13.24, 13.32 and Exercise 13.6.16. The functions and their
inward endpoint derivatives are the same in both examples. Only the metric
on the source changes. The exponent in the book is `n + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Topology

variable {a b : ℝ}

def example_13_24 (hab : a < b) (f : COneInterval13 hab) : C(Icc a b, ℝ) := f.slope

abbrev IntervalDifferentiationOperator := @example_13_24

theorem p848_l39 (hab : a < b) (f : COneInterval13 hab) (t : Icc a b) :
    example_13_24 hab f t = derivWithin (IccExtend hab.le f.value) (Icc a b) t.val :=
  ((f.derivative t).derivWithin (uniqueDiffOn_Icc hab t.val t.property)).symm

abbrev DifferentiationUsesTheRelativeDerivative := @p848_l39

theorem p849_l04 (hab : a < b) : Function.Injective (fun f : COneInterval13 hab => f.value) := by
  intro f g h
  change f.value = g.value at h
  have hd : f.slope = g.slope := by
    apply ContinuousMap.ext
    intro t
    change example_13_24 hab f t = example_13_24 hab g t
    rw [p848_l39, p848_l39, h]
  exact ((exercise_13_4_14 hab).2.1 f g).mp (by simp [cOneDist13, h, hd])

abbrev ValuesDetermineTheContinuousDerivative := @p849_l04

private def valueSupMetric13 (hab : a < b) : MetricSpace (COneInterval13 hab) :=
  MetricSpace.induced (fun f : COneInterval13 hab => f.value) (p849_l04 hab) inferInstance

def p852_l54 (n : ℕ) : UnitCOne13 where
  value := ⟨fun t => Chapter09.ScaledPower n t.val, by
    unfold Chapter09.ScaledPower Chapter09.p563_l29
    fun_prop⟩
  slope := ⟨fun t => t.val ^ n, continuous_subtype_val.pow n⟩
  derivative t := by
    refine (Chapter09.example_9_5.1 n t.val).congr_of_mem ?_ t.property
    intro x hx
    simp only [projIcc_of_mem zero_le_one hx, ContinuousMap.coe_mk]

abbrev ScaledPowersAsContinuouslyDifferentiableMaps := p852_l54

theorem p852_l56 (n : ℕ) (t : Icc (0 : ℝ) 1) :
    (p852_l54 n).value t = t.val ^ (n + 1) / ((n : ℝ) + 1) ∧
      example_13_24 zero_lt_one (p852_l54 n) t = t.val ^ n := ⟨rfl, rfl⟩

abbrev ScaledPowersDifferentiateToPowers := p852_l56

section SupOnly

local instance : MetricSpace UnitCOne13 := valueSupMetric13 zero_lt_one

theorem p852_l53 (u : ℕ → UnitCOne13) (f : UnitCOne13) :
    Tendsto u atTop (𝓝 f) ↔ TendstoUniformly (fun n t => (u n).value t) f.value atTop := by
  rw [← continuousUniform13 (fun n => (u n).value) f.value,
    tendsto_iff_dist_tendsto_zero (f := u),
    tendsto_iff_dist_tendsto_zero (f := fun n => (u n).value)]
  rfl

abbrev SupOnlyCOneConvergenceMeansUniformConvergence := p852_l53

theorem p852_l54_limit : Tendsto p852_l54 atTop (𝓝 (zeroCOne13 zero_lt_one)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ unitFraction13_tendsto
  intro n
  change dist (p852_l54 n).value (0 : C(Icc (0 : ℝ) 1, ℝ)) ≤ unitFraction13 n
  apply (ContinuousMap.dist_le (unitFraction13_mem n).1).mpr
  intro t
  change dist ((p852_l54 n).value t) 0 ≤ unitFraction13 n
  rw [(p852_l56 n t).1, Real.dist_eq, sub_zero, abs_div,
    abs_of_nonneg (pow_nonneg t.property.1 _), abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ t.property.1 t.property.2) (by positivity)

abbrev ScaledPowersVanishInValueSupDistance := p852_l54_limit

theorem p853_l04 :
    ¬ ∃ g, Tendsto (example_13_24 zero_lt_one ∘ p852_l54) atTop (𝓝 g) := by
  rintro ⟨g, hg⟩
  have ht : Tendsto unitPowers13 atTop (𝓝 g) := hg.comp (tendsto_add_atTop_nat 1)
  have he := (exercise_13_4_13_a ht).2 0 note_298.1
  rw [he] at ht
  exact note_298.2 (((continuousUniform13 _ _).mp ht).tendsto_at _)

abbrev PowerDerivativesHaveNoSupLimit := p853_l04

theorem example_13_32 :
    example_13_24 zero_lt_one (zeroCOne13 zero_lt_one) = 0 ∧
      (¬ ContinuousAt (example_13_24 zero_lt_one) (zeroCOne13 zero_lt_one)) ∧
      ¬ Continuous (example_13_24 (show (0 : ℝ) < 1 from zero_lt_one)) := by
  have hn : ¬ ContinuousAt (example_13_24 zero_lt_one) (zeroCOne13 zero_lt_one) :=
    fun h => p853_l04 ⟨_, h.tendsto.comp p852_l54_limit⟩
  exact ⟨rfl, hn, fun h => hn h.continuousAt⟩

abbrev DifferentiationIsNotContinuousForTheValueSupMetric := example_13_32

end SupOnly

theorem exercise_13_6_16_a (hab : a < b) :
    MetricLaws (cOneDist13 (hab := hab)) ∧ ∀ f g : COneInterval13 hab,
      IsGreatest (range fun t => |f.value t - g.value t|) (dist f.value g.value) ∧
      IsGreatest (range fun t => |f.slope t - g.slope t|) (dist f.slope g.slope) ∧
      cOneDist13 f g = dist f.value g.value + dist f.slope g.slope :=
  ⟨exercise_13_4_14 hab, fun f g => ⟨p837_l09 hab _ _, p837_l09 hab _ _, rfl⟩⟩

abbrev TwoAttainedMaximaGiveTheCOneMetric := @exercise_13_6_16_a

theorem exercise_13_6_16_b (hab : a < b) :
    let m := metricOfLaws (exercise_13_6_16_a hab).1
    @Continuous (COneInterval13 hab) (C(Icc a b, ℝ)) m.toUniformSpace.toTopologicalSpace
      inferInstance (example_13_24 hab) := by
  refine continuousOfMetricBound13 (exercise_13_6_16_a hab).1 (example_13_24 hab) ?_
  intro f g
  exact le_add_of_nonneg_left (show 0 ≤ dist f.value g.value from dist_nonneg)

abbrev DifferentiationIsContinuousForTheTwoMaximumMetric := @exercise_13_6_16_b

end Bruckner.ElementaryRealAnalysis.Chapter13
