import Copson.MetricSpaces.Chapter07.SequenceSpaces
import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Filter Set Topology
open Copson.MetricSpaces.Chapter02 Copson.MetricSpaces.Chapter07
namespace Copson.MetricSpaces.Chapter08

abbrev InfiniteMatrix := ℕ → ℕ → ℂ
variable {A : InfiniteMatrix} {k : ℝ}

def p123_l20 (A : InfiniteMatrix) (c x : ℕ → ℂ) := MatrixTransform A x (x-c)
abbrev InfiniteSystem := p123_l20

abbrev p124_l02 := BoundedSequences ℂ
abbrev BoundedColumn := p124_l02

theorem p124_l02_b : CompleteSpace BoundedColumn := inferInstance
abbrev CompleteBoundedColumns := p124_l02_b

theorem p124_l04 (x y : BoundedColumn) :
    dist x y = ⨆ j, ‖x j-y j‖ := p032_l26 x y
abbrev BoundedColumnDistance := p124_l04

def p124_l05 (row : ℕ → ℂ) (x : ℕ → ℂ) :=
  ∃ value, Tendsto (fun n => ∑ j ∈ Finset.range n, row j * x j) atTop (𝓝 value)
abbrev OrderedRowConverges := p124_l05

def p124_l10 (z : ℂ) := if z = 0 then (1 : ℂ) else (‖z‖ : ℂ)/z
abbrev RowPhase := p124_l10

theorem p124_l11 (z : ℂ) : ‖RowPhase z‖ = 1 ∧ z * RowPhase z = (‖z‖ : ℂ) := by
  by_cases vanishing : z = 0
  · simp [RowPhase, p124_l10, vanishing]
  · simp [RowPhase, p124_l10, vanishing, norm_div, norm_ne_zero_iff.mpr vanishing,
      mul_div_cancel₀ _ vanishing]

abbrev RowPhaseProperties := p124_l11

theorem p124_l13 {row : ℕ → ℂ}
    (every : ∀ x : BoundedColumn, OrderedRowConverges row x) :
    Summable fun j => ‖row j‖ := by
  let phase : BoundedColumn := ⟨fun j => RowPhase (row j),
    memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; exact (p124_l11 _).1.le⟩⟩
  obtain ⟨value, limit⟩ := every phase
  have realLimit : Tendsto (fun n => ∑ j ∈ Finset.range n, ‖row j‖) atTop (𝓝 value.re) := by
    simpa [Function.comp_def, phase, (p124_l11 _).2, Complex.re_sum] using
      (Complex.continuous_re.tendsto value).comp limit
  obtain ⟨upper, bounds⟩ := realLimit.bddAbove_range
  exact summable_of_sum_range_le (fun j => norm_nonneg _) (fun n => bounds ⟨n, rfl⟩)
abbrev BoundedInputsForceAbsoluteRows := @p124_l13

def p124_l17 (A : InfiniteMatrix) (k : ℝ) :=
  ∀ i, (Summable fun j => ‖A i j‖) ∧ (∑' j, ‖A i j‖) ≤ k
abbrev RowSumBound := p124_l17

def rowValue (row x : ℕ → ℂ) := ∑' j, row j * x j

theorem p124_l18 (rows : RowSumBound A k) (x : BoundedColumn) (i : ℕ) :
    (Summable fun j => A i j * x j) ∧ ‖rowValue (A i) x‖ ≤ k * ‖x‖ := by
  have summable := (rows i).1.mul_right ‖x‖
  have major (j : ℕ) : ‖A i j * x j‖ ≤ ‖A i j‖ * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x j) (norm_nonneg _)
  have absolute := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) major summable
  refine ⟨absolute.of_norm, (norm_tsum_le_tsum_norm absolute).trans
    ((absolute.tsum_le_tsum major summable).trans ?_)⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (rows i).2 (norm_nonneg _)
abbrev BoundedRowEvaluation := @p124_l18

def p124_l19 (rows : RowSumBound A k) (x : BoundedColumn) : BoundedColumn :=
  ⟨fun i => rowValue (A i) x, memℓp_infty ⟨k*‖x‖, by
    rintro _ ⟨i, rfl⟩
    exact (p124_l18 rows x i).2⟩⟩
abbrev BoundedMatrixProduct := @p124_l19

theorem p124_l19_b (rows : RowSumBound A k) (x : BoundedColumn) :
    MatrixTransform A x (p124_l19 rows x) :=
  fun i => (p124_l18 rows x i).1.hasSum.tendsto_sum_nat
abbrev BoundedProductOrderedRows := @p124_l19_b

def p124_l22 (rows : RowSumBound A k) (c x : BoundedColumn) := p124_l19 rows x + c
abbrev BoundedAffineStep := @p124_l22

lemma rowDifference {row x y : ℕ → ℂ} (left : Summable fun j => row j * x j)
    (right : Summable fun j => row j * y j) :
    rowValue row x - rowValue row y = rowValue row (x-y) := by
  simp only [rowValue, Pi.sub_apply, mul_sub, left.tsum_sub right]

theorem p124_l24 (rows : RowSumBound A k) (c x y : BoundedColumn) :
    p124_l22 rows c x - p124_l22 rows c y = p124_l19 rows (x-y) := by
  rw [p124_l22, p124_l22, add_sub_add_right_eq_sub]
  exact Subtype.ext (funext fun i => rowDifference (p124_l18 rows x i).1 (p124_l18 rows y i).1)
abbrev BoundedImageDifference := @p124_l24

theorem p124_l25 (rows : RowSumBound A k) (c x y : BoundedColumn) (i : ℕ) :
    ‖p124_l22 rows c x i - p124_l22 rows c y i‖ ≤ ∑' j, ‖A i j‖ * ‖x j-y j‖ := by
  change ‖(p124_l22 rows c x - p124_l22 rows c y) i‖ ≤ _
  rw [p124_l24]
  have absolute := (p124_l18 rows (x-y) i).1.norm
  change ‖∑' j, A i j * (x-y) j‖ ≤ _
  simpa only [norm_mul, lp.coeFn_sub, Pi.sub_apply] using norm_tsum_le_tsum_norm absolute
abbrev BoundedRowTriangle := @p124_l25

theorem p124_l26 (rows : RowSumBound A k) (c x y : BoundedColumn) :
    dist (p124_l22 rows c x) (p124_l22 rows c y) ≤ k * dist x y := by
  rw [dist_eq_norm, p124_l24, dist_eq_norm]
  exact lp.norm_le_of_forall_le' _ fun i => (p124_l18 rows (x-y) i).2
abbrev BoundedSystemEstimate := @p124_l26

theorem p125_l02 (rows : RowSumBound A k) (positive : 0 < k) (small : k < 1)
    (c : BoundedColumn) : ContractionOn k univ (p124_l22 rows c) :=
  ⟨⟨positive, fun x _ y _ => p124_l26 rows c x y⟩, small⟩
abbrev BoundedSystemContraction := @p125_l02

lemma matrixFixedCriterion {x c y : ℕ → ℂ} (product : MatrixTransform A x y) :
    InfiniteSystem A c x ↔ y + c = x := by
  rw [← eq_sub_iff_add_eq]
  exact ⟨fun solution => funext fun i => tendsto_nhds_unique (product i) (solution i),
    fun equal => by rw [equal] at product; exact product⟩

theorem p125_l06 (rows : RowSumBound A k) (positive : 0 < k) (small : k < 1)
    (c : BoundedColumn) : ∃! x : BoundedColumn, InfiniteSystem A c x := by
  have criterion (x : BoundedColumn) : InfiniteSystem A c x ↔ p124_l22 rows c x = x := by
    rw [matrixFixedCriterion (p124_l19_b rows x)]
    constructor
    · intro same
      apply lp.ext
      exact same
    · intro same
      exact congrArg (fun z : BoundedColumn => (z : ℕ → ℂ)) same
  simp_rw [criterion]
  exact globalFixed positive.le small (p124_l26 rows c)
abbrev UniqueBoundedColumnSolution := @p125_l06

end Copson.MetricSpaces.Chapter08
