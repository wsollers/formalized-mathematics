import Copson.MetricSpaces.Chapter08.FixedPoints
import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Function Matrix Set Metric
namespace Copson.MetricSpaces.Chapter08

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) {k : ℝ}

def p122_l06 (x : Fin n → ℂ) := A *ᵥ x + c
abbrev AffineSystem := @p122_l06

theorem p121_l16 (x : Fin n → ℂ) :
    AffineSystem A c x = x ↔ ∀ i, x i = (∑ j, A i j * x j) + c i :=
  eq_comm.trans funext_iff
abbrev FiniteSystemCoordinates := @p121_l16

theorem p121_l22 (x : Fin n → ℂ) :
    AffineSystem A c x = x ↔ (1-A) *ᵥ x = c := by
  simp only [AffineSystem, p122_l06, sub_mulVec, one_mulVec, sub_eq_iff_eq_add]
  rw [add_comm, eq_comm]
abbrev FiniteSystemResidual := @p121_l22

theorem p121_l25 : (∃! x, AffineSystem A c x = x) ↔ IsUnit (1-A) := by
  constructor
  · intro unique
    by_contra singular
    obtain ⟨x, fixed, only⟩ := unique
    rcases p117_l11 (1-A) c singular with empty | many
    · have member : x ∈ {y | IsFixedPt (fun z => (1-(1-A)) *ᵥ z + c) y} := by
        simpa [IsFixedPt, AffineSystem, p122_l06] using fixed
      rw [empty] at member
      exact member
    · apply many
      apply (Set.finite_singleton x).subset
      intro y member
      apply only
      simpa [Set.mem_setOf_eq, IsFixedPt, AffineSystem, p122_l06] using member
  · intro regular
    simpa [IsFixedPt, AffineSystem, p122_l06] using p117_l10 (1-A) c regular
abbrev FiniteUniquenessCriterion := @p121_l25

theorem p122_l03 (x y : Fin n → ℂ) {radius : ℝ} (nonneg : 0 ≤ radius) :
    dist x y ≤ radius ↔ ∀ i, ‖x i-y i‖ ≤ radius := by
  simpa only [dist_eq_norm] using (dist_pi_le_iff (f := x) (g := y) nonneg)
abbrev MaximumColumnDistance := @p122_l03

theorem p122_l04 (n : ℕ) : CompleteSpace (Fin n → ℂ) := inferInstance
abbrev CompleteMaximumColumns := p122_l04

theorem p122_l08 (x y : Fin n → ℂ) (i : Fin n) :
    AffineSystem A c x i - AffineSystem A c y i = ∑ j, A i j * (x j-y j) := by
  change (A *ᵥ x) i + c i - ((A *ᵥ y) i + c i) = (A *ᵥ (x-y)) i
  rw [mulVec_sub, Pi.sub_apply, add_sub_add_right_eq_sub]
abbrev FiniteRowDifference := @p122_l08

theorem p122_l09 (x y : Fin n → ℂ) (i : Fin n) :
    ‖AffineSystem A c x i - AffineSystem A c y i‖ ≤ ∑ j, ‖A i j‖ * ‖x j-y j‖ := by
  rw [p122_l08]
  simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * (x j-y j))
abbrev FiniteRowTriangle := @p122_l09

theorem p122_l10 (nonneg : 0 ≤ k) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k) (x y : Fin n → ℂ) :
    dist (AffineSystem A c x) (AffineSystem A c y) ≤ k * dist x y := by
  apply (p122_l03 _ _ (by positivity)).mpr
  intro i
  refine (p122_l09 A c x y i).trans ?_
  calc
    _ ≤ ∑ j, ‖A i j‖ * dist x y := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((p122_l03 x y dist_nonneg).mp le_rfl j) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (rows i) dist_nonneg
abbrev MaximumRowBound := @p122_l10

theorem p122_l11 (positive : 0 < k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k) :
    ContractionOn k univ (AffineSystem A c) :=
  ⟨⟨positive, fun x _ y _ => p122_l10 A c positive.le rows x y⟩, small⟩
abbrev RowSumContraction := @p122_l11

theorem p122_l14 (positive : 0 < k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k)
    (a : Fin n → ℂ) (moving : AffineSystem A c a ≠ a) {δ : ℝ}
    (large : dist a (AffineSystem A c a)/(1-k) < δ) :
    0 < dist a (AffineSystem A c a) ∧ ∃! z, z ∈ ball a δ ∧ AffineSystem A c z = z := by
  have displacement := dist_pos.mpr moving.symm
  exact ⟨displacement, p118_l27 ((div_pos displacement (sub_pos.mpr small)).trans large)
    ⟨⟨positive, fun x _ y _ => p122_l10 A c positive.le rows x y⟩, small⟩
    ((div_lt_iff₀ (sub_pos.mpr small)).mp large)⟩
abbrev SufficientColumnRadius := @p122_l14

theorem p122_l17 (nonneg : 0 ≤ k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k) :
    ∃! x, AffineSystem A c x = x :=
  globalFixed nonneg small (p122_l10 A c nonneg rows)
abbrev RowSumSolution := @p122_l17

theorem p122_l23 (nonneg : 0 ≤ k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k)
    {z : ℂ} {v : Fin n → ℂ} (different : v ≠ 0) (eigen : A *ᵥ v = z • v) : ‖z‖ < 1 := by
  have estimate := p122_l10 A 0 nonneg rows v 0
  simp [AffineSystem, p122_l06, eigen, norm_smul] at estimate
  exact (le_of_mul_le_mul_right estimate (norm_pos_iff.mpr different)).trans_lt small
abbrev RowSumEigenvalueDisc := @p122_l23

theorem p122_l24 (nonneg : 0 ≤ k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k)
    {z : ℂ} {v : Fin n → ℂ} (different : v ≠ 0) (eigen : (1-A) *ᵥ v = z • v) :
    ‖z-1‖ < 1 ∧ z ≠ 0 := by
  rw [sub_mulVec, one_mulVec] at eigen
  have shifted : A *ᵥ v = (1-z) • v := by
    rw [sub_smul, one_smul, ← eigen, sub_sub_cancel]
  have short := p122_l23 A nonneg small rows different shifted
  rw [norm_sub_rev] at short
  exact ⟨short, by rintro rfl; simp at short⟩
abbrev ShiftedEigenvalueDisc := @p122_l24

theorem p122_l25 (nonneg : 0 ≤ k) (small : k < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ k) :
    IsUnit (1-A) := (p121_l25 A 0).mp (p122_l17 A 0 nonneg small rows)
abbrev RowCriterionNonsingular := @p122_l25

theorem p122_l26 : ∃ B : Matrix (Fin 1) (Fin 1) ℂ,
    IsUnit (1-B) ∧ (1 ≤ ∑ j, ‖B 0 j‖) ∧ 1 ≤ ∑ i, ∑ j, ‖B i j‖^2 := by
  refine ⟨-1, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    norm_num
  · simp
  · simp
abbrev NeitherMatrixBoundNecessary := p122_l26

abbrev p123_l02 (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev SquareColumns := p123_l02

theorem p123_l04 (x y : SquareColumns n) :
    dist x y ^ 2 = ∑ j, ‖x j-y j‖^2 := by
  simpa only [dist_eq_norm] using EuclideanSpace.dist_sq_eq x y
abbrev ColumnSquaredDistance := @p123_l04

theorem p123_l05 (n : ℕ) : CompleteSpace (SquareColumns n) := inferInstance
abbrev CompleteSquareColumns := p123_l05

def euclideanStep (x : SquareColumns n) : SquareColumns n :=
  WithLp.toLp 2 (AffineSystem A c (WithLp.ofLp x))

theorem p123_l06 (x y : SquareColumns n) :
    dist (euclideanStep A c x) (euclideanStep A c y)^2 =
      ∑ i, ‖∑ j, A i j * (x j-y j)‖^2 := by
  rw [p123_l04]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖^2)
    (p122_l08 A c x.ofLp y.ofLp i)
abbrev EuclideanImageDifference := @p123_l06

theorem p123_l07 (x y : SquareColumns n) :
    dist (euclideanStep A c x) (euclideanStep A c y)^2 ≤
      ∑ i, (∑ j, ‖A i j‖ * ‖x j-y j‖)^2 := by
  rw [p123_l04]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (p122_l09 A c x.ofLp y.ofLp i) 2
abbrev SquaredRowTriangle := @p123_l07

theorem p123_l08 (x y : SquareColumns n) :
    dist (euclideanStep A c x) (euclideanStep A c y)^2 ≤
      (∑ i, ∑ j, ‖A i j‖^2) * dist x y^2 := by
  rw [p123_l04, p123_l04 x y, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => le_trans ?_
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j-y j‖))
  exact pow_le_pow_left₀ (norm_nonneg _) (p122_l09 A c x.ofLp y.ofLp i) 2
abbrev FrobeniusSquaredBound := @p123_l08

theorem p123_l10 (energy : (∑ i, ∑ j, ‖A i j‖^2) = k^2) (small : k^2 < 1)
    (x y : SquareColumns n) :
    dist (euclideanStep A c x) (euclideanStep A c y) ≤ |k| * dist x y := by
  have estimate := p123_l08 A c x y
  rw [energy, ← sq_abs k, ← mul_pow] at estimate
  exact le_of_sq_le_sq estimate (by positivity)
abbrev EuclideanContractionBound := @p123_l10

theorem p123_l10_literal_counterexample :
    let B := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (∑ i, ∑ j, ‖B i j‖^2) - (1/2 : ℝ)^2 < 1 ∧
      ¬ ∃ ratio, ContractionOn ratio univ (euclideanStep B 0) := by
  intro B
  refine ⟨by norm_num [B], ?_⟩
  rintro ⟨ratio, contracts⟩
  let v : SquareColumns 1 := WithLp.toLp 2 (fun _ => 1)
  have different : v ≠ 0 := by
    intro equal
    have atZero := congrArg (fun u : SquareColumns 1 => u 0) equal
    change (1 : ℂ) = 0 at atZero
    exact one_ne_zero atZero
  have short := p118_l19 contracts (mem_univ v) (mem_univ 0) different
  simpa [euclideanStep, AffineSystem, p122_l06, B] using short
abbrev SubtractionDoesNotForceContraction := p123_l10_literal_counterexample

theorem p123_l12 (energy : (∑ i, ∑ j, ‖A i j‖^2) = k^2) (small : k^2 < 1) :
    ∃! x, euclideanStep A c x = x :=
  globalFixed (abs_nonneg k) (by nlinarith [sq_abs k]) (p123_l10 A c energy small)
abbrev FrobeniusSolution := @p123_l12

theorem p123_l16 (small : (∑ i, ∑ j, ‖A i j‖^2) < 1)
    {z : ℂ} {v : Fin n → ℂ} (different : v ≠ 0) (eigen : A *ᵥ v = z • v) : ‖z‖ < 1 := by
  let u : SquareColumns n := WithLp.toLp 2 v
  have positive : 0 < ‖u‖^2 := pow_pos (norm_pos_iff.mpr (fun h =>
    different (congrArg WithLp.ofLp h))) _
  have estimate := p123_l08 A 0 u 0
  have action : euclideanStep A 0 u = z • u := by
    change WithLp.toLp 2 (A *ᵥ v + 0) = _
    rw [add_zero, eigen]; rfl
  have zero : euclideanStep A 0 0 = 0 := by simp [euclideanStep, AffineSystem, p122_l06]
  rw [action, zero, dist_zero_right, norm_smul, dist_zero_right, mul_pow] at estimate
  nlinarith [(le_of_mul_le_mul_right estimate positive).trans_lt small]
abbrev FrobeniusEigenvalueDisc := @p123_l16

theorem p123_l17 (small : (∑ i, ∑ j, ‖A i j‖^2) < 1) : IsUnit (1-A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro singular
  obtain ⟨v, different, kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (1-A)).mpr singular
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at kernel
  have short := p123_l16 A small (z := 1) different (by rw [one_smul, kernel.symm])
  simp at short
abbrev FrobeniusCriterionNonsingular := @p123_l17

end Copson.MetricSpaces.Chapter08
