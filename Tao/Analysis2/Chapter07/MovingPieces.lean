import Tao.Analysis2.Chapter07.FivePieces
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Remark 7.3.4, PDFs 170–171. A rigid reassembly into two unit
balls forces a nonmeasurable piece. For this aside use the completion
of the usual Borel volume on Euclidean space. The proof works for
any finite number of pieces. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Metric Function MeasureTheory
open scoped ENNReal

theorem rotatedVolume (r : RotationThree) (t : SpaceThree) {s : Set SpaceThree}
    (hs : NullMeasurableSet s volume) : volume (moved r t s) = volume s := by
  have he : moved r t s = (fun x => -t + x) ⁻¹' (r.val.symm ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨r.val.symm (-t+x),hx,by simp⟩
  rw [he,measure_preimage_add]
  exact r.val.symm.measurePreserving.measure_preimage hs

theorem shiftedBallVolume (a : SpaceThree) :
    volume (closedBall a 1) = volume (closedBall (0:SpaceThree) 1) := by
  have he : closedBall a 1 = (fun x => -a + x) ⁻¹' closedBall 0 1 := by
    ext x
    simp [mem_closedBall,dist_eq_norm,sub_eq_neg_add]
  rw [he,measure_preimage_add]

theorem remark_7_3_4_nonmeasurable {k : ℕ} (P : Fin k → Set SpaceThree)
    (r : Fin k → RotationThree) (t : Fin k → SpaceThree) (a b : SpaceThree)
    (hd : Pairwise (Disjoint on P)) (hP : (⋃ i, P i) = closedBall 0 1)
    (hab : Disjoint (closedBall a 1) (closedBall b 1))
    (hQ : (⋃ i, moved (r i) (t i) (P i)) = closedBall a 1 ∪ closedBall b 1) :
    ∃ i, ¬ NullMeasurableSet (P i) volume := by
  by_contra! hm
  have hp := measure_iUnion₀ (hd.mono fun _ _ h => h.aedisjoint) hm
  rw [hP] at hp
  have hq := measure_iUnion_le (μ := volume) (fun i => moved (r i) (t i) (P i))
  rw [hQ,measure_union hab measurableSet_closedBall,shiftedBallVolume a,
    shiftedBallVolume b] at hq
  simp_rw [fun i => rotatedVolume (r i) (t i) (hm i),← hp] at hq
  have pos := measure_closedBall_pos volume (0 : SpaceThree) zero_lt_one
  exact (ENNReal.lt_add_right measure_closedBall_lt_top.ne pos.ne').not_ge hq

abbrev NonmeasurableReassemblyPiece := @remark_7_3_4_nonmeasurable

theorem p171_l05 (h : fivePieceParadox) :
    ∃ s : Set SpaceThree, s ⊆ closedBall 0 1 ∧ ¬ NullMeasurableSet s volume := by
  obtain ⟨P,r,t,a,b,_,hd,hP,_,hab,hQ⟩ := h
  obtain ⟨i,hi⟩ := remark_7_3_4_nonmeasurable P r t a b hd hP hab hQ
  exact ⟨P i,hP ▸ subset_iUnion P i,hi⟩

abbrev NonmeasurableSubsetOfBall := p171_l05

end

end Tao.Analysis2.Chapter07
