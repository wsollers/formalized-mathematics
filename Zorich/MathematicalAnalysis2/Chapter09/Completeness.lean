import Zorich.MathematicalAnalysis2.Chapter09.Coordinates
import Zorich.MathematicalAnalysis1.Chapter03.Existence
import Zorich.MathematicalAnalysis1.Chapter07.Limits

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology
open scoped ENNReal
open Zorich.MathematicalAnalysis1

variable {X : Type*} [MetricSpace X]

-- PDF 38:10–12. Shift the threshold by one for the strict tails.
theorem definition_9_5_1 (x : ℕ → X) :
    CauchySeq x ↔ ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N, dist (x m) (x n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro cauchy ε positive
    obtain ⟨N,small⟩ := cauchy ε positive
    exact ⟨N,fun m hm n hn => small m hm.le n hn.le⟩
  intro cauchy ε positive
  obtain ⟨N,small⟩ := cauchy ε positive
  exact ⟨N+1,fun m hm n hn => small m hm n hn⟩

-- PDF 38:13–17. The book places the proposed limit first.
theorem definition_9_5_2 (x : ℕ → X) (a : X) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto (fun n => dist a (x n)) atTop (𝓝 0) := by
  simp_rw [dist_comm a]
  exact tendsto_iff_dist_tendsto_zero

def p038_l17 (x : ℕ → X) := ∃ a, Tendsto x atTop (𝓝 a)

-- PDF 38:19–20. Use the sequential characterization from Volume I.
theorem definition_9_5_3 (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ x : ℕ → X, CauchySeq x → p038_l17 x :=
  Chapter07.p437_l51 X

-- PDF 38:21–23. Apply the numerical Cauchy criterion.
theorem example_9_5_1 : CompleteSpace ℝ :=
  (definition_9_5_3 ℝ).mpr fun _ => Chapter03.theorem_3_1_4.mpr

-- PDF 38:24–27. A common limit gives the other direction of
-- the criterion, without any completeness assumption.
theorem p038_l24 {x : ℕ → X} (convergent : p038_l17 x) : CauchySeq x := by
  obtain ⟨a,tends⟩ := convergent
  apply (definition_9_5_1 x).mpr
  intro ε positive
  obtain ⟨N,near⟩ := Metric.tendsto_atTop.mp tends (ε / 2) (half_pos positive)
  refine ⟨N,fun m hm n hn => ?_⟩
  have bounds := add_lt_add (near m hm.le) (near n hn.le)
  rw [add_halves,dist_comm (x n)] at bounds
  exact (dist_triangle _ a _).trans_lt bounds

theorem p038_l26 (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ x : ℕ → X, p038_l17 x ↔ CauchySeq x := by
  rw [definition_9_5_3]
  exact ⟨fun complete x => ⟨p038_l24,complete x⟩,fun criterion x => (criterion x).mpr⟩

-- PDF 38:28–31. The reciprocal sequence lives in the punctured
-- line, but its unique real limit is the omitted point.
abbrev PuncturedLine := {x : ℝ // x ≠ 0}

def reciprocal (n : ℕ) : PuncturedLine :=
  ⟨1 / Chapter03.rank n,(one_div_pos.mpr (Chapter03.rank_pos n)).ne'⟩

theorem p038_l30 : CauchySeq reciprocal ∧ ¬ p038_l17 reciprocal := by
  have realLimit : Tendsto (fun n => (reciprocal n).val) atTop (𝓝 0) :=
    Chapter03.example_3_1_1.1
  constructor
  · have realCauchy : CauchySeq (fun n => (reciprocal n).val) := p038_l24 ⟨0,realLimit⟩
    exact (definition_9_5_1 reciprocal).mpr
      ((definition_9_5_1 (fun n => (reciprocal n).val)).mp realCauchy)
  rintro ⟨a,limit⟩
  have other : Tendsto (fun n => (reciprocal n).val) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp limit
  exact a.property (tendsto_nhds_unique other realLimit)

theorem example_9_5_2 : ¬ CompleteSpace PuncturedLine :=
  fun complete => p038_l30.2 ((definition_9_5_3 _).mp complete _ p038_l30.1)

-- PDF 38:32–33. The finite power distances agree with §9.1.
lemma p038_l32 {p : ℝ≥0∞} (positive : 0 < p.toReal) {n : ℕ}
    (x y : PiLp p (fun _ : Fin n => ℝ)) : dist x y = p019_l33 p.toReal x y := by
  simp only [PiLp.dist_eq_sum positive,Real.dist_eq,p019_l33]

-- Assemble the scalar limits as in Volume I §7.2.1. Both the
-- maximum metric and the power metrics have the product uniformity.
theorem example_9_5_3 (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (Fin n → ℝ) ∧ CompleteSpace (PiLp p (fun _ : Fin n => ℝ)) := by
  have maximum : CompleteSpace (Fin n → ℝ) := by
    apply (definition_9_5_3 _).mpr
    intro x cauchy
    have scalar (i : Fin n) : CauchySeq (fun m => x m i) := by
      apply (definition_9_5_1 _).mpr
      intro ε positive
      obtain ⟨N,small⟩ := (definition_9_5_1 x).mp cauchy ε positive
      exact ⟨N,fun m hm k hk => (dist_le_pi_dist _ _ i).trans_lt (small m hm k hk)⟩
    choose limit tends using fun i => Chapter03.theorem_3_1_4.mpr (scalar i)
    exact ⟨limit,tendsto_pi_nhds.mpr tends⟩
  exact ⟨maximum,(PiLp.uniformEquiv p (fun _ : Fin n => ℝ)).completeSpace_iff.mpr maximum⟩

abbrev FundamentalMetricSequence := @definition_9_5_1
abbrev DistanceFromLimit := @definition_9_5_2
abbrev ConvergentMetricSequence := @p038_l17
abbrev CompleteMetricSpace := @definition_9_5_3
abbrev CompleteRealLine := example_9_5_1
abbrev ConvergentIsCauchy := @p038_l24
abbrev MetricCauchyCriterion := @p038_l26
abbrev IncompletePuncturedLine := example_9_5_2
abbrev ReciprocalHasNoLimitInPuncturedLine := p038_l30
abbrev StandardPowerDistances := @p038_l32
abbrev CompleteCoordinateSpaces := @example_9_5_3

end
end Zorich.MathematicalAnalysis2.Chapter09
