import Zorich.MathematicalAnalysis2.Chapter11.IntervalCover
import Zorich.MathematicalAnalysis2.Chapter11.IntegrableFunctionsBounded
import Zorich.MathematicalAnalysis2.Chapter11.MeasureZeroCovers

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology

variable {n : ℕ}

theorem CoordinateInterval.compact (I : CoordinateInterval n) : IsCompact I.points := by
  have product : I.points = univ.pi (fun i => Icc (I.lower i) (I.upper i)) := by
    ext x
    simp only [CoordinateInterval.points, definition_11_1_1, mem_setOf_eq, Set.mem_pi,
      mem_univ, forall_const, mem_Icc]
  rw [product]
  exact isCompact_univ_pi fun _ => isCompact_Icc

-- Definition 9 allows closed boxes. Enlarge each one slightly
-- before applying the finite subcover argument to the interiors.
theorem CoordinateInterval.enlarge (I : CoordinateInterval n) {ε : ℝ} (positive : 0 < ε) :
    ∃ K : CoordinateInterval n, I.points ⊆ interior K.points ∧ K.volume < I.volume + ε := by
  let volumeAt := fun t : ℝ => ∏ i, (I.upper i + t - (I.lower i - t))
  have continuous : Continuous volumeAt := by unfold volumeAt; fun_prop
  have initial : volumeAt 0 = I.volume := by
    simp [volumeAt, CoordinateInterval.volume, definition_11_1_2]
  obtain ⟨δ, radius, close⟩ :=
    Metric.continuousAt_iff.mp (continuous.continuousAt (x := 0)) ε positive
  let t := δ/2
  have grow : 0 < t := half_pos radius
  let K : CoordinateInterval n :=
    ⟨fun i => I.lower i - t, fun i => I.upper i + t,
      fun i => (sub_le_self _ grow.le).trans ((I.ordered i).trans (le_add_of_nonneg_right grow.le))⟩
  refine ⟨K, ?_, ?_⟩
  · rw [CoordinateInterval.interiorPoints]
    exact fun _ member i => ⟨(sub_lt_self _ grow).trans_le (member i).1,
      (member i).2.trans_lt (lt_add_of_pos_right _ grow)⟩
  · have near : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos grow]
      exact half_lt_self radius
    have bound := close near
    rw [initial, Real.dist_eq, abs_lt] at bound
    change volumeAt t < I.volume + ε
    linarith

-- The finite subcover uses the same indices as the countable
-- family, so the corresponding finite sum can be compared directly.
private theorem finiteVolumeBound {κ : Type} (I : CoordinateInterval n)
    (K : κ → CoordinateInterval n) (cover : I.points ⊆ ⋃ k, interior (K k).points) :
    ∃ s : Finset κ, I.volume ≤ ∑ k ∈ s, (K k).volume := by
  obtain ⟨s, finiteCover⟩ := I.compact.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  have closedCover : I.points ⊆ ⋃ k : s, (K k.val).points := by
    intro x member
    obtain ⟨k, inList, inside⟩ := mem_iUnion₂.mp (finiteCover member)
    exact mem_iUnion.mpr ⟨⟨k, inList⟩, interior_subset inside⟩
  refine ⟨s, ?_⟩
  rw [← Finset.sum_attach s (fun k => (K k).volume)]
  exact lemma_11_1_1_c I (fun k : s => K k.val) closedCover

-- PDF 127:13–16, 44–45. As in §6.1.3(d), compactness reduces
-- the question to the finite covering inequality, here Lemma 1(c).
theorem lemma_11_1_2_d (I : CoordinateInterval n) (proper : I.Nondegenerate) :
    ¬ MeasureZero I.points := by
  classical
  intro null
  have positive : 0 < I.volume :=
    Finset.prod_pos fun i _ => sub_pos.mpr (proper i)
  let ε := I.volume / 3
  have allowance : 0 < ε := div_pos positive (by norm_num)
  obtain ⟨κ, countable, J, covers, converges, small⟩ := null ε allowance
  letI : Countable κ := countable
  obtain ⟨number, distinct⟩ := Countable.exists_injective_nat κ
  let share := fun m : ℕ => ε / 2 / 2 ^ m
  have sharePositive (m) : 0 < share m := by unfold share; positivity
  have total : HasSum share ε := hasSum_geometric_two' ε
  choose K contains cost using fun k => (J k).enlarge (sharePositive (number k))
  have cover : I.points ⊆ ⋃ k, interior (K k).points :=
    covers.trans (iUnion_mono contains)
  obtain ⟨s, finiteBound⟩ := finiteVolumeBound I K cover
  have original : ∑ k ∈ s, (J k).volume ≤ ε :=
    (converges.sum_le_tsum s (fun k _ => (J k).volume_nonneg)).trans small
  have extra : ∑ k ∈ s, share (number k) ≤ ε := by
    have bound := total.summable.sum_le_tsum (s.image number) (fun m _ => (sharePositive m).le)
    rw [Finset.sum_image distinct.injOn] at bound
    exact bound.trans_eq total.tsum_eq
  have tooSmall : I.volume ≤ ε + ε := calc
    I.volume ≤ ∑ k ∈ s, (K k).volume := finiteBound
    _ ≤ ∑ k ∈ s, ((J k).volume + share (number k)) :=
      Finset.sum_le_sum fun k _ => (cost k).le
    _ ≤ ε + ε := by rw [Finset.sum_add_distrib]; exact add_le_add original extra
  unfold ε at tooSmall
  linarith

abbrev NondegenerateIntervalIsNotMeasureZero := @lemma_11_1_2_d

end Zorich.MathematicalAnalysis2.Chapter11
