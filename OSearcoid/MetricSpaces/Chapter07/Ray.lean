import OSearcoid.MetricSpaces.Chapter07.Bounds

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Bornology Filter Chapter01 Chapter02 Chapter06
open scoped Topology

abbrev inversion := example_1_1_12.1.toSpace

theorem p300_l72 (n : ℕ) :
    inversion.dist (countsOnRay 0) (countsOnRay n) = 1 - reciprocal n ∧
    inversion.dist (countsOnRay 0) (countsOnRay n) < 1 := by
  obtain ⟨positive, small⟩ := reciprocalBounds n
  have formula : inversion.dist (countsOnRay 0) (countsOnRay n) = 1 - reciprocal n := by
    change |(((0 : ℕ) : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹| = _
    simpa [reciprocal, one_div] using abs_of_nonneg (sub_nonneg.mpr small)
  exact ⟨formula, formula.trans_lt (sub_lt_self _ positive)⟩
abbrev InverseDistanceFromOneToCount := p300_l72

theorem p300_l73 (n : ℕ) :
    inversion.dist (inversesOnRay 0) (inversesOnRay n) = n := by
  change |(reciprocal 0)⁻¹ - (reciprocal n)⁻¹| = (n : ℝ)
  simp [reciprocal, one_div]
abbrev InverseDistanceFromOneToReciprocal := p300_l73

theorem exercise_7_4_counts : boundedFor inversion (range countsOnRay) := by
  letI := inversion.toPseudoMetricSpace
  exact isBounded_ball.subset (show range countsOnRay ⊆ ball (countsOnRay 0) 1 by
    rintro _ ⟨n, rfl⟩
    rw [mem_ball, dist_comm]
    exact (p300_l72 n).2)
abbrev CountingPointsBoundedUnderInversion := exercise_7_4_counts

theorem exercise_7_4_inverses : ¬ boundedFor inversion (range inversesOnRay) := by
  intro bound
  obtain ⟨C, controls⟩ := (boundedForPairs _ _).mp bound
  obtain ⟨n, large⟩ := exists_nat_gt C
  exact large.not_ge ((p300_l73 n).symm.trans_le
    (controls _ (mem_range_self 0) _ (mem_range_self n)))
abbrev ReciprocalPointsUnboundedUnderInversion := exercise_7_4_inverses

theorem example_7_1_4 :
    letI := inversion
    Diameter (range countsOnRay) = 1 ∧ Diameter (range inversesOnRay) = ⊤ := by
  have limit : Tendsto (fun n => ((1 - reciprocal n : ℝ) : EReal)) atTop (𝓝 1) := by
    simpa using (EReal.tendsto_coe.mpr ((tendsto_const_nhds (x := (1 : ℝ))).sub example_6_1_7))
  letI := inversion
  refine ⟨le_antisymm ?_ (le_of_tendsto limit ?_), ?_⟩
  · apply iSup₂_le
    rintro _ ⟨m, rfl⟩
    apply iSup₂_le
    rintro _ ⟨n, rfl⟩
    have bound : inversion.dist (countsOnRay m) (countsOnRay n) ≤ 1 := by
      change |((m : ℝ)+1)⁻¹ - ((n : ℝ)+1)⁻¹| ≤ 1
      rw [← one_div, ← one_div, abs_le]
      change -1 ≤ reciprocal m - reciprocal n ∧ reciprocal m - reciprocal n ≤ 1
      constructor <;> linarith [(reciprocalBounds m).1, (reciprocalBounds m).2,
        (reciprocalBounds n).1, (reciprocalBounds n).2]
    exact_mod_cast bound
  · exact Eventually.of_forall fun n => by
      rw [← (p300_l72 n).1]
      exact dist_le_diameter (mem_range_self 0) (mem_range_self n)
  exact not_lt_top_iff.mp (mt theorem_7_1_1_i.mpr exercise_7_4_inverses)
abbrev ExactDiametersAfterRayInversion := example_7_1_4

def shortRay : Set Chapter05.Ray := {x | x.val < 1}

theorem p300_l67 : IsBounded shortRay ∧ ¬ boundedFor inversion shortRay := by
  constructor
  · apply Metric.isBounded_iff.mpr
    refine ⟨1, fun x hx y hy => ?_⟩
    change dist x.val y.val ≤ 1
    rw [Real.dist_eq, abs_le]
    change x.val < 1 at hx
    change y.val < 1 at hy
    constructor <;> linarith [mem_Ioi.mp x.property, mem_Ioi.mp y.property]
  intro bound
  apply exercise_7_4_inverses
  letI := inversion.toPseudoMetricSpace.toBornology
  have enlarged : IsBounded (insert (inversesOnRay 0) shortRay) :=
    (show IsBounded shortRay from bound).insert _
  apply enlarged.subset
  rintro _ ⟨_ | n, rfl⟩
  · exact mem_insert _ _
  right
  change 1 / (((n + 1 : ℕ) : ℝ)+1) < 1
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]
abbrev ShortPositiveIntervalLosesItsBound := p300_l67

theorem example_7_2_3 :
    Chapter04.TopologicallyEquivalent inversion (inferInstance : MetricSpace Chapter05.Ray) ∧
    IsBounded (range inversesOnRay) ∧ ¬ boundedFor inversion (range inversesOnRay) :=
  ⟨question_6_8_7.1, question_6_8_7_usual.2.isBounded_range, exercise_7_4_inverses⟩
abbrev EqualRayTopologiesHaveDifferentBoundedSets := example_7_2_3

theorem exercise_7_2 :
    Chapter04.definition_4_5_2_metric (X := fun _ : Unit => Chapter05.Ray) singleMetric.toSpace ∧
    IsBounded shortRay ∧ ¬ boundedFor singleMetric.toSpace (univ.pi fun _ : Unit => shortRay) := by
  refine ⟨example_6_10_2.1, p300_l67.1, fun bound => p300_l67.2 ?_⟩
  obtain ⟨C, controls⟩ := (boundedForPairs _ _).mp bound
  exact (boundedForPairs _ _).mpr ⟨C, fun x hx y hy =>
    controls (fun _ => x) (fun _ _ => hx) (fun _ => y) (fun _ _ => hy)⟩
abbrev AProductMetricCanUnboundABoundedBox := exercise_7_2

end OSearcoid.MetricSpaces.Chapter07
