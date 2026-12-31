import Zorich.MathematicalAnalysis2.Chapter11.IntervalSubdivision

namespace Zorich.MathematicalAnalysis2.Chapter11

open Set IntervalGrid

-- PDF 124:25–32. Supplied proof of Lemma 1(c). In the same
-- subdivision as in part (b), each cell with center in I now
-- contributes to at least one term of the covering sum.
theorem lemma_11_1_1_c {n : ℕ} {κ : Type*} [Fintype κ] (I : CoordinateInterval n)
    (J : κ → CoordinateInterval n) (cover : I.points ⊆ ⋃ j, (J j).points) :
    I.volume ≤ ∑ j, (J j).volume := by
  obtain ⟨S, whole, pieces⟩ := commonCuts I J
  rw [volumeByCells whole]
  simp_rw [fun j => volumeByCells (pieces j)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Fintype.piFinset (fun _ : Fin n => S))]
  refine Finset.sum_le_sum fun x _ => ?_
  have nonnegative (j) (_ : j ∈ Finset.univ) : 0 ≤ contribution S (J j) x := by
    unfold contribution
    exact indicator_nonneg (fun _ _ => cellVolume_nonneg S x) _
  by_cases inside : center S x ∈ I.points
  · obtain ⟨j, member⟩ := mem_iUnion.mp (cover inside)
    have counted : contribution S I x = contribution S (J j) x := by
      unfold contribution
      rw [indicator_of_mem inside, indicator_of_mem member]
    exact counted.trans_le (Finset.single_le_sum nonnegative (Finset.mem_univ j))
  · rw [contribution, indicator_of_notMem inside]
    exact Finset.sum_nonneg nonnegative

abbrev VolumeBoundByFiniteIntervalCover := @lemma_11_1_1_c

end Zorich.MathematicalAnalysis2.Chapter11
