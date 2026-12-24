import Zorich.MathematicalAnalysis2.Chapter09.Confinality

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology
open Zorich.MathematicalAnalysis1.Chapter03

universe u
variable {X : Type*} [MetricSpace X]

-- PDF 43:31. No enlargement is needed in the complete case.
theorem p043_l31 (complete : CompleteSpace X) : CompleteExtension (id : X → X) :=
  ⟨⟨isometry_id,denseRange_id⟩,complete⟩

def constantSequence (x : X) : FundamentalSequence X :=
  ⟨fun _ => x,p038_l24 ⟨x,tendsto_const_nhds⟩⟩

-- PDF 44:6–15. The original points are the classes containing
-- constant sequences and the distances between them are unchanged.
def p044_l06 (x : X) : p043_l39 X := sequenceClass (constantSequence x)

theorem p044_l12 (X : Type*) [MetricSpace X] : Isometry (p044_l06 (X := X)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact tendsto_nhds_unique (p043_l43 (constantSequence x) (constantSequence y))
    (tendsto_const_nhds (x := dist x y))

-- PDF 44:19–26. For n fixed in the tail, let m tend to infinity
-- in d(xₙ,xₘ) ≤ ε/2. Formula (9.19) then gives the required bound.
theorem p044_l22 (u : FundamentalSequence X) :
    Tendsto (p044_l06 ∘ u.val) atTop (𝓝 (sequenceClass u)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨N,near⟩ := Metric.cauchySeq_iff.mp u.property (ε / 2) (half_pos positive)
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (half_lt_self positive)⟩
  apply le_of_tendsto (p043_l43 (constantSequence (u.val n)) u)
  exact (eventually_ge_atTop N).mono fun m hm => (near n hn m hm).le

theorem p044_l19 (X : Type*) [MetricSpace X] : DenseRange (p044_l06 (X := X)) := by
  intro s
  refine Quotient.inductionOn s fun u => mem_closure_iff_seq_limit.mpr ?_
  exact ⟨p044_l06 ∘ u.val,fun n => mem_range_self (u.val n),p044_l22 u⟩

-- PDF 44:27–32. Approximate each class to within the reciprocal
-- of its positive index, as in Volume I.
theorem p044_l28 (s : ℕ → p043_l39 X) :
    ∃ x : ℕ → X, ∀ n, dist (s n) (p044_l06 (x n)) < 1 / rank n := by
  choose x close using fun n =>
    Metric.denseRange_iff.mp (p044_l19 X) (s n) _ (one_div_pos.mpr (rank_pos n))
  exact ⟨x,close⟩

theorem p044_l30 {s : ℕ → p043_l39 X} {x : ℕ → X}
    (close : ∀ n, dist (s n) (p044_l06 (x n)) < 1 / rank n) :
    Tendsto (fun n => dist (s n) (p044_l06 (x n))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds example_3_1_1.1
    (fun _ => dist_nonneg) (fun n => (close n).le)

theorem p044_l31 {s : ℕ → p043_l39 X} {x : ℕ → X} (cauchy : CauchySeq s)
    (close : ∀ n, dist (s n) (p044_l06 (x n)) < 1 / rank n) :
    CauchySeq (p044_l06 ∘ x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨N,near⟩ := Metric.cauchySeq_iff.mp cauchy _ third
  obtain ⟨M,small⟩ := eventually_atTop.1 ((p044_l30 close).eventually (gt_mem_nhds third))
  refine ⟨max N M,fun m hm n hn => ?_⟩
  have middle := near m ((le_max_left N M).trans hm) n ((le_max_left N M).trans hn)
  have left : dist (s m) (p044_l06 (x m)) < ε / 3 := small m ((le_max_right N M).trans hm)
  have right : dist (s n) (p044_l06 (x n)) < ε / 3 := small n ((le_max_right N M).trans hn)
  have bound := (abs_le.mp (p042_l15 (s m) (s n) (p044_l06 (x m)) (p044_l06 (x n)))).1
  simp only [Function.comp_apply]
  linarith

-- PDF 44:32–35. Pull the approximants back to X, take the
-- class they define and use (9.19) to return to the original sequence.
theorem p044_l27 (X : Type*) [MetricSpace X] : CompleteSpace (p043_l39 X) := by
  apply (definition_9_5_3 _).mpr
  intro s cauchy
  obtain ⟨x,close⟩ := p044_l28 s
  have sourceCauchy := (cauchyUnderIsometry (p044_l12 X) x).mp (p044_l31 cauchy close)
  let u : FundamentalSequence X := ⟨x,sourceCauchy⟩
  refine ⟨sequenceClass u,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have upper := (p044_l30 close).add (tendsto_iff_dist_tendsto_zero.mp (p044_l22 u))
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => dist_triangle _ (p044_l06 (x n)) _)

theorem proposition_9_5_2 (X : Type u) [MetricSpace X] :
    ∃ Y : Type u, ∃ _metric : MetricSpace Y, CompleteSpace Y ∧ definition_9_5_5_prime X Y :=
  ⟨p043_l39 X,confinalMetric,p044_l27 X,p043_l23.mpr ⟨p044_l06,p044_l12 X,p044_l19 X⟩⟩

abbrev CompleteSpaceIsOwnCompletion := @p043_l31
abbrev ConstantClass := @p044_l06
abbrev ConstantClassIsometry := @p044_l12
abbrev ConvergenceToSequenceClass := @p044_l22
abbrev DensityOfConstantClasses := @p044_l19
abbrev ReciprocalApproximation := @p044_l28
abbrev ApproximationErrorVanishes := @p044_l30
abbrev CauchyConstantApproximants := @p044_l31
abbrev CompletenessOfConfinalClasses := @p044_l27
abbrev ExistenceOfCompletion := @proposition_9_5_2

end
end Zorich.MathematicalAnalysis2.Chapter09
