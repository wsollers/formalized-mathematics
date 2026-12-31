import Zorich.MathematicalAnalysis2.Chapter11.IntervalPartitions
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Metric
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}

-- Use Euclidean distance in ℝⁿ for the diameter of each cell.
def CoordinateInterval.diameter (K : CoordinateInterval n) : ℝ :=
  Metric.diam ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' K.points)

-- PDF 125:13–16. The set of cells is finite and contains the cell
-- with the first subinterval in every coordinate.
def definition_11_1_4 (P : IntervalPartition I) : ℝ :=
  Finset.univ.sup' ⟨fun _ => 0, Finset.mem_univ _⟩ (fun j : P.Index => (P.cell j).diameter)

abbrev IntervalPartition.mesh := @definition_11_1_4

-- PDF 125:17–20. Each cell carries its own distinguished point.
structure definition_11_1_5 (I : CoordinateInterval n) where
  partition : IntervalPartition I
  tag : partition.Index → Fin n → ℝ
  member : ∀ j, tag j ∈ (partition.cell j).points

abbrev TaggedPartition := @definition_11_1_5

-- Divide a nontrivial side into m+1 equal pieces, with m chosen
-- large enough for the desired bound on each coordinate length.
private theorem shortAxisPartition {a b δ : ℝ} (ordered : a ≤ b) (positive : 0 < δ) :
    ∃ P : AxisPartition a b, ∀ j : Fin (P.last + 1),
      P.cut j.succ - P.cut j.castSucc < δ := by
  rcases ordered.eq_or_lt with rfl | increasing
  · refine ⟨⟨0, fun _ => a, rfl, rfl, monotone_const, fun h => (lt_irrefl _ h).elim,
      fun _ => rfl⟩, ?_⟩
    intro j
    simpa using positive
  obtain ⟨m, enough⟩ := exists_nat_gt ((b-a) / δ)
  let step := (b-a) / ((m : ℝ) + 1)
  have denominator : 0 < (m : ℝ) + 1 := by positivity
  have stepPos : 0 < step := div_pos (sub_pos.mpr increasing) denominator
  have stepSmall : step < δ := by
    apply (div_lt_iff₀ denominator).mpr
    have larger := (div_lt_iff₀ positive).mp enough
    linarith
  let cut := fun j : Fin (m + 2) => a + j.val * step
  have strict : StrictMono cut := by
    intro i j before
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr (show i.val < j.val from before)) stepPos) a
  have finish : cut (Fin.last (m+1)) = b := by
    simp only [cut, Fin.val_last, Nat.cast_add, Nat.cast_one, step]
    rw [mul_div_cancel₀ _ denominator.ne', add_sub_cancel]
  refine ⟨⟨m, cut, by simp [cut], finish, strict.monotone, fun _ => strict,
    fun same => (increasing.ne same).elim⟩, ?_⟩
  intro j
  change cut j.succ - cut j.castSucc < δ
  simp only [cut, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul]
  linarith

-- PDF 125:24–25. First make each Euclidean diameter at most d/2.
-- Continuity of the coordinate identification at zero supplies a
-- common bound on side lengths that suffices in every cell.
theorem arbitrarilyFinePartitions (I : CoordinateInterval n) {d : ℝ} (positive : 0 < d) :
    ∃ Q : TaggedPartition I, Q.partition.mesh < d := by
  have continuous : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp _ _
  obtain ⟨δ, radius, small⟩ :=
    Metric.continuousAt_iff.mp (continuous.continuousAt (x := 0)) (d/2) (half_pos positive)
  choose P short using fun i => shortAxisPartition (I.ordered i) radius
  let grid : IntervalPartition I := P
  let Q : TaggedPartition I := ⟨grid, fun j => (grid.cell j).lower,
    fun j i => ⟨le_rfl, (grid.cell j).ordered i⟩⟩
  refine ⟨Q, ?_⟩
  unfold IntervalPartition.mesh definition_11_1_4
  rw [Finset.sup'_lt_iff]
  intro j _
  apply lt_of_le_of_lt _ (half_lt_self positive)
  apply Metric.diam_le_of_forall_dist_le (half_pos positive).le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have near : dist (x - y) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm]
    apply (dist_pi_lt_iff radius).mpr
    intro i
    have width : (grid.cell j).upper i - (grid.cell j).lower i < δ := short i (j i)
    obtain ⟨leftX, rightX⟩ := hx i
    obtain ⟨leftY, rightY⟩ := hy i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have bound := small near
  rw [WithLp.toLp_sub, WithLp.toLp_zero, dist_zero_right, ← dist_eq_norm] at bound
  exact bound.le

-- PDF 125:21–23. The base consists of all mesh sublevel sets B_d
-- for strictly positive d. The smaller bound works for an intersection.
def p125_l21 (I : CoordinateInterval n) : FilterBasis (TaggedPartition I) where
  sets := {B | ∃ d > 0, B = {Q | Q.partition.mesh < d}}
  nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  inter_sets := by
    rintro _ _ ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩
    exact ⟨_, ⟨min d e, lt_min hd he, rfl⟩, fun Q h =>
      lt_min_iff.mp (show Q.partition.mesh < min d e from h)⟩

abbrev PartitionMeshBasis := @p125_l21

-- Every base member contains a tagged partition, even when the
-- original interval has one or more degenerate sides.
theorem p125_l24 (I : CoordinateInterval n) : NeBot (p125_l21 I).filter := by
  apply (p125_l21 I).hasBasis.neBot_iff.mpr
  rintro _ ⟨d, positive, rfl⟩
  exact arbitrarilyFinePartitions I positive

abbrev NontrivialBasisOfFinePartitions := @p125_l24

end
end Zorich.MathematicalAnalysis2.Chapter11
