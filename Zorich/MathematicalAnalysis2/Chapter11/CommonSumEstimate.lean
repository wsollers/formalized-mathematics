import Zorich.MathematicalAnalysis2.Chapter11.IntersectionSubdivision
import Zorich.MathematicalAnalysis2.Chapter11.TripledCoverVolume
import Zorich.MathematicalAnalysis2.Chapter11.OscillationOnRemainder

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric
open scoped Classical
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n} (f : I.points → ℝ)
  (T : TaggedPartition I) (Q : IntervalPartition I)

/-- The contribution of row i to the sum of the absolute differences. -/
def rowError (i : T.partition.Index) : ℝ :=
  ∑ j : Q.Index, |f (T.point i) - f (T.partition.commonTag Q i j)| *
    (T.partition.cell i).overlapVolume (Q.cell j)

-- PDF 130:27–29. Expand each volume by the intersections in
-- its row. The first sum on the left uses the original tags of P′.
theorem differenceByRows :
    RiemannSum f T - T.partition.commonSum Q f =
      ∑ i : T.partition.Index, ∑ j : Q.Index,
        (f (T.point i) - f (T.partition.commonTag Q i j)) *
          (T.partition.cell i).overlapVolume (Q.cell j) := by
  rw [realRiemannSum, IntervalPartition.commonSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.partition.rowVolume Q i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

-- PDF 130:29–33. Split by the parent cells, so all the pieces
-- in a single row enter the same sum.
theorem p130_l27 (first : T.partition.Index → Prop) :
    |RiemannSum f T - T.partition.commonSum Q f| ≤
      (∑ i ∈ Finset.univ.filter first, rowError f T Q i) +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ first i), rowError f T Q i := by
  rw [differenceByRows, Finset.sum_filter_add_sum_filter_not]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg ((T.partition.cell i).overlapVolume_nonneg (Q.cell j))]

abbrev SplitCommonSumComparisonByParentCell := @p130_l27

private theorem rowEstimate (i : T.partition.Index) {b : ℝ}
    (bound : ∀ y : I.points, y.val ∈ (T.partition.cell i).points →
      |f (T.point i) - f y| ≤ b) :
    rowError f T Q i ≤ b * (T.partition.cell i).volume := by
  rw [T.partition.rowVolume Q i, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases meets : ((T.partition.cell i).points ∩ (Q.cell j).points).Nonempty
  · exact mul_le_mul_of_nonneg_right
      (bound _ (T.partition.commonTag_mem Q i j meets).1)
      (CoordinateInterval.overlapVolume_nonneg _ _)
  · simp [CoordinateInterval.overlapVolume, meets]

variable {ι : Type} [Fintype ι] (J : ι → CoordinateInterval n)

-- PDF 130:34–36. Retain the actual covering volume in the bound,
-- so its strict inequality with ε can be used in the last step.
theorem p130_l34 {M : ℝ} (bounded : ∀ x, |f x| ≤ M) :
    (∑ i ∈ Finset.univ.filter (fun i => (T.partition.cell i).points ⊆ tripledCover J),
      rowError f T Q i) ≤ 2 * M * (3 ^ n * ∑ k, (J k).volume) := by
  let A := Finset.univ.filter fun i => (T.partition.cell i).points ⊆ tripledCover J
  let pieces := fun i : A => T.partition.cell i.val
  let triples := fun k => (J k).expand (show (1 : ℝ) < 3 by norm_num)
  have covered (i : A) : (pieces i).points ⊆ tripledCover J := (Finset.mem_filter.mp i.property).2
  have separate : Pairwise fun i j => Disjoint (interior (pieces i).points)
      (interior (pieces j).points) := fun _ _ distinct =>
    T.partition.disjointInteriors (mt Subtype.ext distinct)
  have volume := volumeSumBoundByCover pieces triples separate covered
  simp only [triples, CoordinateInterval.expand_volume] at volume
  rw [← Finset.mul_sum] at volume
  have nonnegative : 0 ≤ M := (abs_nonneg _).trans (bounded (T.point (fun _ => 0)))
  apply le_trans _ (mul_le_mul_of_nonneg_left volume (by positivity))
  rw [Finset.mul_sum, ← Finset.sum_attach A (rowError f T Q)]
  refine Finset.sum_le_sum fun i _ => rowEstimate f T Q i.val fun y _ => ?_
  have triangle := abs_sub (f (T.point i.val)) (f y)
  linarith [bounded (T.point i.val), bounded y]

abbrev CommonSumErrorInsideTripledCover := @p130_l34

-- PDF 130:37–39. Both tags in a nonempty intersection belong to
-- the original cell indexed by i. Its Euclidean diameter is below δ.
omit [Fintype ι] in
theorem p130_l37 {ε δ : ℝ} (positive : 0 < ε) (fine : T.partition.mesh < δ)
    (split : ∀ i, (T.partition.cell i).points ⊆ tripledCover J ∨
      (T.partition.cell i).points ⊆ remainingPart I J)
    (close : ∀ x : I.points, x.val ∈ remainingPart I J →
      ∀ y : I.points, y.val ∈ remainingPart I J →
        dist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) ≤ δ → |f x - f y| < 2 * ε) :
    (∑ i ∈ Finset.univ.filter (fun i => ¬ (T.partition.cell i).points ⊆ tripledCover J),
      rowError f T Q i) ≤ 2 * ε * I.volume := by
  let P := T.partition
  let B := Finset.univ.filter fun i => ¬ (P.cell i).points ⊆ tripledCover J
  have total := lemma_11_1_1_b I P.cell P.unionCells P.disjointInteriors
  have volume : (∑ i ∈ B, (P.cell i).volume) ≤ I.volume :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun i _ _ => (P.cell i).volume_nonneg)).trans_eq total.symm
  apply le_trans _ (mul_le_mul_of_nonneg_left volume (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i member
  have good := (split i).resolve_left (Finset.mem_filter.mp member).2
  apply rowEstimate f T Q i
  intro y inside
  let embed : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have bounded := ((P.cell i).compact.image (show Continuous embed from
    PiLp.continuous_toLp _ _)).isBounded
  have within : dist (embed (T.point i).val) (embed y.val) ≤ (P.cell i).diameter :=
    Metric.dist_le_diam_of_mem bounded (mem_image_of_mem embed (T.member i))
      (mem_image_of_mem embed inside)
  have diameter : (P.cell i).diameter ≤ P.mesh :=
    Finset.le_sup' (fun j => (P.cell j).diameter) (Finset.mem_univ i)
  exact (close (T.point i) (good (T.member i)) y (good inside)
    (within.trans (diameter.trans fine.le))).le

abbrev CommonSumErrorOnCompactRemainder := @p130_l37

end
end Zorich.MathematicalAnalysis2.Chapter11
