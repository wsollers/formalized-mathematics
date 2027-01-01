import Zorich.MathematicalAnalysis2.Chapter11.OscillationCellCover

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set
open Zorich.MathematicalAnalysis1.Chapter03

variable {n : ℕ} {I : CoordinateInterval n} {f : I.points → ℝ} {ε : ℝ}

-- PDF 129:24–31. On a cell in A the supremum of the differences
-- is at least ε/2. Use the smaller ε/3 so no extremizer is needed.
private theorem orderedPair {S : Set I.points} (positive : 0 < ε)
    (large : ENNReal.ofReal (ε / 2) ≤ osc f S) :
    ∃ x ∈ S, ∃ y ∈ S, ε / 3 < f x - f y := by
  by_contra! bounded
  have small : osc f S ≤ ENNReal.ofReal (ε / 3) := by
    apply Metric.ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    exact abs_sub_le_iff.mpr ⟨bounded x hx y hy, bounded y hy x hx⟩
  have gap : ENNReal.ofReal (ε / 3) < ENNReal.ofReal (ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos positive)).mpr (by linarith)
  exact gap.not_ge (large.trans small)

-- Pick the same lower corner twice on B. On A choose the tags
-- so that every selected difference has the same positive sign.
private theorem separatedTags (P : IntervalPartition I) (f : I.points → ℝ)
    (positive : 0 < ε) :
    ∃ Q R : TaggedPartition I, Q.partition = P ∧ R.partition = P ∧
      ∃ difference : P.Index → ℝ,
        (∀ j ∈ P.largeCells f ε, ε / 3 < difference j) ∧
        RiemannSum f Q - RiemannSum f R =
          ∑ j ∈ P.largeCells f ε, difference j * (P.cell j).volume := by
  classical
  let A := P.largeCells f ε
  have pair (j : P.Index) :
      ∃ x ∈ P.cellDomain j, ∃ y ∈ P.cellDomain j,
        (j ∈ A → ε / 3 < f x - f y) ∧ (j ∉ A → x = y) := by
    by_cases selected : j ∈ A
    · have large := ((P.mem_largeCells f ε j).mp selected).2
      obtain ⟨x, hx, y, hy, greater⟩ := orderedPair positive large
      exact ⟨x, hx, y, hy, fun _ => greater, fun outside => (outside selected).elim⟩
    · have corner : (P.cell j).lower ∈ (P.cell j).points := fun i =>
        ⟨le_rfl, (P.cell j).ordered i⟩
      let x : I.points := ⟨(P.cell j).lower, P.cellSubset j corner⟩
      exact ⟨x, corner, x, corner, fun inside => (selected inside).elim, fun _ => rfl⟩
  choose x first y second tags using pair
  let Q : TaggedPartition I := ⟨P, fun j => (x j).val, first⟩
  let R : TaggedPartition I := ⟨P, fun j => (y j).val, second⟩
  refine ⟨Q, R, rfl, rfl, fun j => f (x j) - f (y j), fun j => (tags j).1, ?_⟩
  rw [realRiemannSum, realRiemannSum, ← Finset.sum_sub_distrib]
  change ∑ j, (f (x j) * (P.cell j).volume - f (y j) * (P.cell j).volume) = _
  simp only [← sub_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ A)
  intro j _ outside
  rw [(tags j).2 outside, sub_self, zero_mul]

-- PDF 129:33–35. If such a uniform lower bound did not exist,
-- the finite covers from group A would witness measure zero.
private theorem selectedVolumeBound (positive : 0 < ε)
    (nonNull : ¬ MeasureZero (oscillationLevel f ε)) :
    ∃ v > 0, ∀ P : IntervalPartition I, v < ∑ j ∈ P.largeCells f ε, (P.cell j).volume := by
  by_contra! smallCovers
  apply nonNull
  intro η tolerance
  obtain ⟨P, small⟩ := smallCovers η tolerance
  let A := P.largeCells f ε
  let boxes := fun j : A => P.cell j.val
  refine ⟨A, inferInstance, boxes, ?_, (hasSum_fintype _).summable, ?_⟩
  · intro x member
    obtain ⟨j, selected, inside⟩ := mem_iUnion₂.mp (p129_l13 P f positive member)
    exact mem_iUnion.mpr ⟨⟨j, selected⟩, inside⟩
  · rw [tsum_fintype]
    rw [← Finset.sum_attach A (fun j => (P.cell j).volume)] at small
    exact small

-- PDF 129:32–35. The last five OCR fragments at lines 48–52
-- belong to this display. The constant c works for every partition.
theorem p129_l24 (positive : 0 < ε) (nonNull : ¬ MeasureZero (oscillationLevel f ε)) :
    ∃ c > 0, ∀ P : IntervalPartition I, ∃ Q R : TaggedPartition I,
      Q.partition = P ∧ R.partition = P ∧
      c < ε / 3 * (∑ j ∈ P.largeCells f ε, (P.cell j).volume) ∧
      ε / 3 * (∑ j ∈ P.largeCells f ε, (P.cell j).volume) <
        |RiemannSum f Q - RiemannSum f R| := by
  obtain ⟨v, width, lower⟩ := selectedVolumeBound positive nonNull
  have third : 0 < ε / 3 := by positivity
  refine ⟨ε / 3 * v, mul_pos third width, fun P => ?_⟩
  obtain ⟨Q, R, first, second, difference, separation, formula⟩ := separatedTags P f positive
  refine ⟨Q, R, first, second, mul_lt_mul_of_pos_left (lower P) third, ?_⟩
  rw [formula, Finset.mul_sum]
  apply lt_of_lt_of_le _ (le_abs_self _)
  have somePositive : ∃ j ∈ P.largeCells f ε, 0 < (P.cell j).volume := by
    by_contra! none
    exact (width.trans (lower P)).not_ge (Finset.sum_nonpos none)
  obtain ⟨j, selected, volume⟩ := somePositive
  exact Finset.sum_lt_sum
    (fun k hk => mul_le_mul_of_nonneg_right (separation k hk).le (P.cell k).volume_nonneg)
    ⟨j, selected, mul_lt_mul_of_pos_right (separation j selected) volume⟩

abbrev TwoTagChoicesSeparateRiemannSums := @p129_l24

-- PDF 129:36–38. The necessary Cauchy estimate follows directly
-- by comparing both sums with the proposed limit.
theorem p129_l36 (integrable : f ∈ RiemannIntegrableFunctions I) :
    AlmostEverywhereOn I.points (ContinuousAt f) := by
  by_contra exceptional
  obtain ⟨m, nonNull⟩ := p129_l05 f exceptional
  have positive : 0 < 1 / (m + 1 : ℝ) := by positivity
  obtain ⟨c, gap, separate⟩ := p129_l24 positive nonNull
  obtain ⟨L, limit⟩ := integrable
  obtain ⟨d, radius, estimate⟩ := (p125_l42 f L).mp limit (c / 2) (half_pos gap)
  obtain ⟨T, fine⟩ := arbitrarilyFinePartitions I radius
  obtain ⟨Q, R, first, second, lower, upper⟩ := separate T.partition
  have left := estimate Q (first.symm ▸ fine)
  have right := estimate R (second.symm ▸ fine)
  rw [Real.norm_eq_abs] at left right
  have triangle := abs_sub_le (RiemannSum f Q) L (RiemannSum f R)
  rw [abs_sub_comm L] at triangle
  exact (lower.trans upper).not_ge (by linarith)

abbrev RiemannIntegrableImpliesContinuousAlmostEverywhere := @p129_l36

end Zorich.MathematicalAnalysis2.Chapter11
