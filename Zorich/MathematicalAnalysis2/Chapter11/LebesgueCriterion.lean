import Zorich.MathematicalAnalysis2.Chapter11.CommonSumEstimate
import Zorich.MathematicalAnalysis2.Chapter11.SeparatedRiemannSums
import Zorich.MathematicalAnalysis2.Chapter11.ContinuousGraphCover

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Metric Chapter09
open scoped Classical

variable {n : ℕ} {I : CoordinateInterval n} {f : I.points → ℝ}

-- Use the boundary distance specified in the text when both
-- boundaries are nonempty. Otherwise use the positive margin
-- of the same nested covers, without taking an empty infimum.
private theorem cellThreshold {ι : Type} [Fintype ι] (J : ι → CoordinateInterval n)
    (proper : ∀ i, (J i).Nondegenerate) (I : CoordinateInterval n) :
    ∃ d > 0, ∀ A : CoordinateInterval n, A.points ⊆ I.points → A.diameter < d →
      A.points ⊆ tripledCover J ∨ A.points ⊆ remainingPart I J := by
  by_cases boundaries : (frontier (doubledCover J)).Nonempty ∧
      (frontier (tripledCover J)).Nonempty
  · have gap := (p129_l47 J (Subset.refl _) proper).2 boundaries.1 boundaries.2
    exact ⟨_, gap, fun _ inside small => p130_l11 I J proper inside small⟩
  obtain ⟨d, positive, margin⟩ := doubledCoverMargin J proper
  refine ⟨d, positive, fun A inside small => ?_⟩
  by_cases meets : ∃ x ∈ A.points, x ∈ interior (doubledCover J)
  · obtain ⟨x, member, inner⟩ := meets
    left
    intro y hy
    have near := (CoordinateInterval.dist_le_diameter member hy).trans_lt small
    exact interior_subset (margin x (interior_subset inner) y near)
  · exact Or.inr fun x hx => ⟨inside hx, fun inner => meets ⟨x, hx, inner⟩⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : I.points → E}

-- The normed-space proof in Remark 2 includes the real case.
-- PDF 130:40–45. Take a positive bound M, as we are free to
-- enlarge any given bound. The strict cover estimate then gives
-- a strict bound for the comparison with the common subdivision.
theorem normedFineSumEstimate {M : ℝ} (positiveBound : 0 < M) (bounded : ∀ x, ‖f x‖ ≤ M)
    (continuous : AlmostEverywhereOn I.points (ContinuousAt f)) {ε : ℝ} (positive : 0 < ε) :
    ∃ r > 0, ∀ T U : TaggedPartition I, T.partition.mesh < r → U.partition.mesh < r →
      ‖RiemannSum f T - RiemannSum f U‖ < 4 * (3 ^ n * M + I.volume) * ε := by
  obtain ⟨_, _, ι, finite, J, proper, interiors, small⟩ := p129_l39 continuous positive
  letI : Fintype ι := finite
  have cover : oscillationLevel f ε ⊆ ⋃ i, (J i).points :=
    interiors.trans (iUnion_mono fun _ => interior_subset)
  obtain ⟨d, gap, alternative⟩ := cellThreshold J proper I
  obtain ⟨_, _, δ, radius, close⟩ := metricRemainderEstimate positive cover proper
  simp only [dist_eq_norm] at close
  have compare (T : TaggedPartition I) (Q : IntervalPartition I)
      (fine : T.partition.mesh < min d δ) :
      ‖RiemannSum f T - T.partition.normedCommonSum Q f‖ < (2 * M * 3 ^ n + 2 * I.volume) * ε := by
    obtain ⟨narrow, short⟩ := lt_min_iff.mp fine
    have split (i : T.partition.Index) :
        (T.partition.cell i).points ⊆ tripledCover J ∨
          (T.partition.cell i).points ⊆ remainingPart I J := by
      have diameter : (T.partition.cell i).diameter ≤ T.partition.mesh :=
        Finset.le_sup' (fun j => (T.partition.cell j).diameter) (Finset.mem_univ i)
      exact alternative _ (T.partition.cellSubset i) (diameter.trans_lt narrow)
    have first := normedCoverEstimate f T Q J bounded
    have second := normedRemainderEstimate f T Q J positive short split close
    have strict : 2 * M * (3 ^ n * ∑ k, (J k).volume) < 2 * M * (3 ^ n * ε) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left small (by positivity)) (by positivity)
    have estimate := normedComparisonByRows f T Q (fun i => (T.partition.cell i).points ⊆ tripledCover J)
    apply (estimate.trans_lt (add_lt_add_of_lt_of_le (first.trans_lt strict) second)).trans_eq
    ring
  refine ⟨min d δ, lt_min gap radius, fun T U fineT fineU => ?_⟩
  have first := compare T U.partition fineT
  have second := compare U T.partition fineU
  rw [IntervalPartition.normedCommonSum_comm, norm_sub_rev] at second
  have triangle := dist_triangle (RiemannSum f T) (T.partition.normedCommonSum U.partition f)
    (RiemannSum f U)
  simp only [dist_eq_norm] at triangle
  apply (triangle.trans_lt (add_lt_add first second)).trans_eq
  ring

-- PDF 130:45–47 and 131:3–6. Apply the Cauchy criterion of §9.6 to the
-- partition basis. Aim for half the tolerance before taking
-- the supremum of differences.
theorem remark_11_1_2_sufficiency [CompleteSpace E] (bounded : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    (continuous : AlmostEverywhereOn I.points (ContinuousAt f)) :
    ∃ A : E, HasRiemannIntegral f A := by
  obtain ⟨B, bound⟩ := bounded
  let M := |B| + 1
  have positiveBound : 0 < M := by unfold M; positivity
  have enlarged (x) : ‖f x‖ ≤ M :=
    (bound x).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  let C := 4 * (3 ^ n * M + I.volume)
  have positiveFactor : 0 < C := by
    have := I.volume_nonneg
    unfold C
    positivity
  letI : (PartitionMeshBasis I).filter.NeBot := p125_l24 I
  apply (proposition_9_6_2 (B := PartitionMeshBasis I) (RiemannSum f)).mpr
  intro η tolerance
  have positive := div_pos (half_pos tolerance) positiveFactor
  obtain ⟨r, radius, estimate⟩ := normedFineSumEstimate positiveBound enlarged continuous positive
  refine ⟨{T | T.partition.mesh < r}, ⟨r, radius, rfl⟩, ?_⟩
  apply lt_of_le_of_lt _ ((ENNReal.ofReal_lt_ofReal_iff tolerance).mpr (half_lt_self tolerance))
  apply Metric.ediam_image_le_iff.mpr
  intro T fineT U fineU
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (estimate T U fineT fineU).le.trans_eq (mul_div_cancel₀ _ positiveFactor.ne')

abbrev LebesgueSufficiencyForCompleteNormedSpaces := @remark_11_1_2_sufficiency

end

-- PDF 130:40–47. For real-valued functions, the norm is absolute value.
theorem p130_l40 {M : ℝ} (positiveBound : 0 < M) (bounded : ∀ x, |f x| ≤ M)
    (continuous : AlmostEverywhereOn I.points (ContinuousAt f)) {ε : ℝ} (positive : 0 < ε) :
    ∃ r > 0, ∀ T U : TaggedPartition I, T.partition.mesh < r → U.partition.mesh < r →
      |RiemannSum f T - RiemannSum f U| < 4 * (3 ^ n * M + I.volume) * ε :=
  normedFineSumEstimate positiveBound bounded continuous positive

abbrev CauchyBoundForFineRiemannSums := @p130_l40

theorem p130_l45 (bounded : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (continuous : AlmostEverywhereOn I.points (ContinuousAt f)) :
    f ∈ RiemannIntegrableFunctions I := by
  letI : CompleteSpace ℝ := example_9_5_1
  exact remark_11_1_2_sufficiency bounded continuous

abbrev BoundedAndContinuousAlmostEverywhereImpliesIntegrable := @p130_l45

-- PDF 128:46–47, 129:3–38 and 130:45–47. Only the boundedness
-- implication needs nondegeneracy, as the counterexample shows.
theorem theorem_11_1_corrected (proper : I.Nondegenerate) (f : I.points → ℝ) :
    f ∈ RiemannIntegrableFunctions I ↔
      (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧ AlmostEverywhereOn I.points (ContinuousAt f) :=
  ⟨fun integrable => ⟨proposition_11_1_1_corrected proper integrable, p129_l36 integrable⟩,
    fun conditions => p130_l45 conditions.1 conditions.2⟩

abbrev LebesgueCriterionOnNondegenerateIntervals := @theorem_11_1_corrected

end Zorich.MathematicalAnalysis2.Chapter11
