import Zorich.MathematicalAnalysis2.Chapter11.NestedIntervalCovers

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set IntervalGrid

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

-- PDF 130:7–10. Apply the common subdivision of Lemma 1(b,c)
-- to both families at once. The covering boxes may overlap.
theorem volumeSumBoundByCover (K : κ → CoordinateInterval n) (J : ι → CoordinateInterval n)
    (separated : Pairwise fun i j => Disjoint (interior (K i).points) (interior (K j).points))
    (covered : ∀ i, (K i).points ⊆ ⋃ j, (J j).points) :
    (∑ i, (K i).volume) ≤ ∑ j, (J j).volume := by
  -- A fixed origin supplies the extra cuts even for empty families.
  let origin : CoordinateInterval n := ⟨0, 0, fun _ => le_rfl⟩
  obtain ⟨S, _, cuts⟩ := commonCuts origin (Sum.elim K J)
  have left (i) : Includes S (K i) := cuts (Sum.inl i)
  have right (j) : Includes S (J j) := cuts (Sum.inr j)
  simp_rw [fun i => volumeByCells (left i), fun j => volumeByCells (right j)]
  let grid := Fintype.piFinset (fun _ : Fin n => S)
  rw [Finset.sum_comm (s := Finset.univ) (t := grid),
    Finset.sum_comm (s := Finset.univ) (t := grid)]
  refine Finset.sum_le_sum fun x _ => ?_
  have nonnegative (j) (_ : j ∈ Finset.univ) : 0 ≤ contribution S (J j) x := by
    unfold contribution
    exact indicator_nonneg (fun _ _ => cellVolume_nonneg S x) _
  by_cases inside : ∃ i, center S x ∈ (K i).points
  · obtain ⟨i, member⟩ := inside
    obtain ⟨j, covering⟩ := mem_iUnion.mp (covered i member)
    -- The midpoint belongs to the interior of every box that
    -- contains it. It is counted exactly once on the left.
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have counted : contribution S (K i) x = contribution S (J j) x := by
        unfold contribution
        rw [indicator_of_mem member, indicator_of_mem covering]
      exact counted.trans_le (Finset.single_le_sum nonnegative (Finset.mem_univ j))
    · intro k _ different
      apply indicator_of_notMem
      intro other
      exact Set.disjoint_left.mp (separated different)
        (centerInterior (left k) other) (centerInterior (left i) member)
  · have zero (i) (_ : i ∈ Finset.univ) : contribution S (K i) x = 0 :=
      indicator_of_notMem (fun member => inside ⟨i, member⟩) _
    rw [Finset.sum_eq_zero zero]
    exact Finset.sum_nonneg nonnegative

theorem p130_l07 (J : ι → CoordinateInterval n) (K : κ → CoordinateInterval n)
    {ε : ℝ} (small : ∑ j, (J j).volume < ε)
    (inside : ∀ i, (K i).points ⊆ tripledCover J)
    (separated : Pairwise fun i j => Disjoint (interior (K i).points) (interior (K j).points)) :
    ∑ i, (K i).volume ≤ 3 ^ n * ε := by
  let triples := fun j => (J j).expand (show (1 : ℝ) < 3 by norm_num)
  apply (volumeSumBoundByCover K triples separated inside).trans
  simp only [triples, CoordinateInterval.expand_volume]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left small.le (by positivity)

abbrev VolumeBoundInsideTripledCover := @p130_l07

end Zorich.MathematicalAnalysis2.Chapter11
