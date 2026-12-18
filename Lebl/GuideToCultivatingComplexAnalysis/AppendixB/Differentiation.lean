import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Uniform
import Lebl.BasicAnalysis1.Chapter06.Corners
import Lebl.BasicAnalysis1.Chapter07.Compact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis1 Chapter06 Chapter07 Set Filter

abbrev example_B_1_14 := example_6_2_8
abbrev OscillatoryDerivatives := example_B_1_14
abbrev p272_l20_counterexample := p239_l24_counterexample
abbrev DiscontinuousDerivativeOfConstantSequenceLimit := p272_l20_counterexample
abbrev p272_l20_corrected := @p239_l24_corrected
abbrev DifferentiateWithoutDerivativeContinuity := @p272_l20_corrected
abbrev theorem_B_1_15 := @theorem_6_2_10
abbrev AnchoredConvergenceOfPrimitives := @theorem_B_1_15
abbrev p272_l28 := @p240_l03
abbrev RecoverFunctionFromAnchor := @p272_l28
abbrev p272_l37 := @p240_l15
abbrev PassToTheOrientedIntegral := @p272_l37
abbrev p273_l03 := @p240_l32
abbrev AnchoredUniformError := @p273_l03
abbrev p273_l101 := @p240_l135
abbrev UnboundedIntervalPointwiseVersion := @p273_l101
abbrev p273_l102 := p240_l136
abbrev LinearFailureOnTheLine := p273_l102

variable {a b : ℝ}

def jetDistance {e : a ≤ b} (u v : Jet a b e) :=
  ‖u.val.1-v.val.1‖ + ‖u.val.2-v.val.2‖

abbrev p273_l106 := @exercise_7_1_12
abbrev SumDistanceOnDerivativeGraphs := @p273_l106

private theorem liftLimit (e : a ≤ b) {u : ℕ → Segment a b} {v : Segment a b}
    (t : SeqLim u v) : UC (fun n => stretch e (u n)) (stretch e v) (Icc a b) := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,h⟩ := Metric.tendsto_atTop.mp t ε he
  refine ⟨N,fun n hn x hx => ?_⟩
  have k := (u n - v).norm_coe_le_norm (projIcc a b e x)
  simp only [dist_eq_norm] at h
  simpa only [stretch,ContinuousMap.sub_apply,Real.norm_eq_abs] using k.trans_lt (h n hn)

theorem example_B_1_16 (e : a < b) (u : ℕ → Jet a b e.le) (k : CauchyBy jetDistance u) :
    ∃ v, LimBy jetDistance u v := by
  have c : CauchySeq (fun n => (u n).val.1) ∧ CauchySeq (fun n => (u n).val.2) := by
    constructor
    · refine Metric.cauchySeq_iff.mpr fun ε he => ?_
      obtain ⟨M,w⟩ := k ε he
      refine ⟨M,fun n hn m hm => ?_⟩
      rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (w n hn m hm)
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨M,w⟩ := k ε he
    refine ⟨M,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (w n hn m hm)
  obtain ⟨f,h⟩ := cauchySeq_tendsto_of_complete c.1
  obtain ⟨g,t⟩ := cauchySeq_tendsto_of_complete c.2
  have d : ∀ n, Chapter04.DerivativesOn (stretch e.le (u n).val.1)
      (stretch e.le (u n).val.2) (Icc a b) := by
    intro n x hx
    exact (stretchVal e.le (u n).val.2 ⟨x,hx⟩).symm ▸ (u n).property ⟨x,hx⟩
  have l := passDeriv ordConnected_Icc d (liftLimit e.le t) (proposition_6_1_7 (liftLimit e.le h))
  have p : ∀ x : Icc a b, HasDerivWithinAt (stretch e.le f) (g x) (Icc a b) x := by
    intro x
    simpa only [stretchVal] using l x x.property
  refine ⟨⟨(f,g),p⟩,fun ε he => ?_⟩
  obtain ⟨N,i⟩ := Metric.tendsto_atTop.mp h _ (half_pos he)
  obtain ⟨M,j⟩ := Metric.tendsto_atTop.mp t _ (half_pos he)
  refine ⟨max N M,fun n hn => ?_⟩
  have z := add_lt_add (i n (le_of_max_le_left hn)) (j n (le_of_max_le_right hn))
  simpa only [jetDistance,dist_eq_norm,add_halves] using z
abbrev CompleteDerivativeGraphs := @example_B_1_16

abbrev exercise_B_1_14 := exercise_6_2_1
abbrev SmoothApproximationOfCorner := exercise_B_1_14
abbrev exercise_B_1_15 := exercise_6_2_2
abbrev WrongLeftDerivativeAtOne := exercise_B_1_15

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
