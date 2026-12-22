import Copson.MetricSpaces.Chapter08.BoundedSystems
import Copson.MetricSpaces.Chapter04.Spaces
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section
open Filter Topology Set
open scoped ComplexConjugate ENNReal
open Copson.MetricSpaces.Chapter04 Copson.MetricSpaces.Chapter07
namespace Copson.MetricSpaces.Chapter08

abbrev p125_l12 := SquareSequences ℂ
abbrev SquareColumn := p125_l12

theorem p125_l12_b : CompleteSpace SquareColumn := inferInstance
abbrev CompleteSquareSummableColumns := p125_l12_b

theorem p125_l15 (x y : SquareColumn) : dist x y ^ 2 = ∑' j, ‖x j-y j‖^2 := by
  rw [dist_eq_norm]
  exact (squareSum (x-y)).tsum_eq.symm
abbrev SquareColumnDistance := p125_l15

lemma squareMember {x : ℕ → ℂ} : Memℓp x 2 ↔ Summable fun j => ‖x j‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (f := x) (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

theorem p123_l24 :
    ∃ (A : InfiniteMatrix) (x : BoundedColumn), InfiniteSystem A 0 x ∧ ¬ Memℓp (⇑x) 2 := by
  let A : InfiniteMatrix := fun i j => if i = j then 1 else 0
  let x : BoundedColumn := ⟨fun _ => 1, memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩
    simp⟩⟩
  refine ⟨A, x, ?_, ?_⟩
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n large
    simp [A, x, Finset.mem_range, large]
  · rw [squareMember]
    intro square
    have limit := square.tendsto_atTop_zero
    have one : Tendsto (fun j => ‖x j‖^2) atTop (𝓝 1) := by simpa [x] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact one_ne_zero (tendsto_nhds_unique one limit)
abbrev SolutionClassDependsOnSequenceSpace := p123_l24

private def partialRow (row : ℕ → ℂ) (n : ℕ) : SquareColumn →L[ℂ] ℂ :=
  ∑ j ∈ Finset.range n, row j • lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j

private lemma partialRow_apply (row : ℕ → ℂ) (n : ℕ) (x : SquareColumn) :
    partialRow row n x = ∑ j ∈ Finset.range n, row j * x j := by
  simp only [partialRow, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rfl

private def truncatedConjugate (row : ℕ → ℂ) (n : ℕ) : SquareColumn :=
  ⟨fun j => if j < n then conj (row j) else 0, squareMember.mpr <|
    summable_of_ne_finset_zero (s := Finset.range n) (by
      intro j outside
      simp [Finset.mem_range] at outside
      simp [not_lt.mpr outside])⟩

private lemma testNorm (row : ℕ → ℂ) (n : ℕ) :
    ‖truncatedConjugate row n‖^2 = ∑ j ∈ Finset.range n, ‖row j‖^2 := by
  rw [← (squareSum (truncatedConjugate row n)).tsum_eq, tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun j inside => by
      simp [truncatedConjugate, Finset.mem_range.mp inside]
  · intro j outside
    simp [truncatedConjugate, show ¬ j < n from mt Finset.mem_range.mpr outside]

theorem p125_l21 {row : ℕ → ℂ} (every : ∀ x : SquareColumn, OrderedRowConverges row x) :
    Summable fun j => ‖row j‖^2 := by
  have bounded (x : SquareColumn) : ∃ C, ∀ n, ‖partialRow row n x‖ ≤ C := by
    obtain ⟨value, limit⟩ := every x
    obtain ⟨C, controls⟩ := limit.norm.bddAbove_range
    exact ⟨C, fun n => by rw [partialRow_apply]; exact controls ⟨n, rfl⟩⟩
  obtain ⟨C, uniform⟩ := banach_steinhaus bounded
  apply summable_of_sum_range_le (c := C^2) (fun _ => sq_nonneg _)
  intro n
  let test := truncatedConjugate row n
  have value : partialRow row n test = (↑(‖test‖^2) : ℂ) := by
    rw [partialRow_apply, testNorm, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j inside => by
      simp [test, truncatedConjugate, Finset.mem_range.mp inside, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  have inequality := ((partialRow row n).le_opNorm test).trans
    (mul_le_mul_of_nonneg_right (uniform n) (norm_nonneg _))
  rw [value, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at inequality
  rw [← testNorm]
  change ‖test‖^2 ≤ C^2
  nlinarith [sq_nonneg (‖test‖-C)]
abbrev UniversalRowRequiresSquares := @p125_l21

theorem p125_l22 (row x : SquareColumn) :
    (Summable fun j => ‖row j‖ * ‖x j‖) ∧
    (∑' j, ‖row j‖ * ‖x j‖) ≤ ‖row‖ * ‖x‖ :=
  lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) row x
abbrev SquareRowAbsoluteBound := p125_l22

lemma summableRow (row x : SquareColumn) : Summable fun j => row j * x j := by
  apply Summable.of_norm
  simpa only [norm_mul] using (p125_l22 row x).1

theorem p125_l23 (row : ℕ → ℂ) :
    (∀ x : SquareColumn, OrderedRowConverges row x) ↔ Summable fun j => ‖row j‖^2 := by
  refine ⟨p125_l21, fun square x => ?_⟩
  exact ⟨_, (summableRow ⟨row, squareMember.mpr square⟩ x).hasSum.tendsto_sum_nat⟩
abbrev SquareColumnRowCriterion := p125_l23

theorem p125_l21_b (row : ℕ → ℂ) :
    (∀ x : SquareColumn, Summable fun j => ‖row j‖ * ‖x j‖) ↔
      Summable fun j => ‖row j‖^2 := by
  refine ⟨fun absolute => p125_l21 fun x => ?_, fun square x =>
    (p125_l22 ⟨row, squareMember.mpr square⟩ x).1⟩
  have converges : Summable fun j => row j * x j :=
    Summable.of_norm (by simpa only [norm_mul] using absolute x)
  exact ⟨_, converges.hasSum.tendsto_sum_nat⟩
abbrev AbsoluteRowCriterion := p125_l21_b

theorem p125_l27 (row x : SquareColumn) :
    ‖rowValue row x‖^2 ≤ (∑' j, ‖row j‖^2) * ‖x‖^2 := by
  have absolute : Summable fun j => ‖row j*x j‖ := by
    simpa only [norm_mul] using (p125_l22 row x).1
  have bound := norm_tsum_le_tsum_norm absolute
  simp only [norm_mul] at bound
  rw [(squareSum row).tsum_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bound.trans (p125_l22 row x).2) 2
abbrev SquaredRowEstimate := p125_l27

variable {A : InfiniteMatrix} {k : ℝ}

def p126_l03 (A : InfiniteMatrix) (k : ℝ) :=
  (∀ i, Summable fun j => ‖A i j‖^2) ∧ HasSum (fun i => ∑' j, ‖A i j‖^2) (k^2)
abbrev MatrixSquareSum := p126_l03

private def squareRow (energy : MatrixSquareSum A k) (i : ℕ) : SquareColumn :=
  ⟨A i, squareMember.mpr (energy.1 i)⟩

def p126_l02 (energy : MatrixSquareSum A k) (x : SquareColumn) : SquareColumn :=
  ⟨fun i => rowValue (A i) x, squareMember.mpr <|
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => p125_l27 (squareRow energy i) x)
      (energy.2.summable.mul_right (‖x‖^2))⟩
abbrev SquareMatrixProduct := @p126_l02

theorem p126_l02_b (energy : MatrixSquareSum A k) (x : SquareColumn) :
    MatrixTransform A x (p126_l02 energy x) :=
  fun i => (summableRow (squareRow energy i) x).hasSum.tendsto_sum_nat
abbrev SquareProductOrderedRows := @p126_l02_b

def p126_l05 (energy : MatrixSquareSum A k) (c x : SquareColumn) := p126_l02 energy x + c
abbrev SquareAffineStep := @p126_l05

theorem p126_l07 (energy : MatrixSquareSum A k) (c x y : SquareColumn) :
    p126_l05 energy c x - p126_l05 energy c y = p126_l02 energy (x-y) := by
  rw [p126_l05, p126_l05, add_sub_add_right_eq_sub]
  exact Subtype.ext (funext fun i => rowDifference (summableRow (squareRow energy i) x)
    (summableRow (squareRow energy i) y))
abbrev SquareProductDifference := @p126_l07

theorem p126_l08 (energy : MatrixSquareSum A k) (c x y : SquareColumn) :
    dist (p126_l05 energy c x) (p126_l05 energy c y)^2 ≤
      ∑' i, (∑' j, ‖A i j‖ * ‖x j-y j‖)^2 := by
  have major (i : ℕ) : (∑' j, ‖A i j‖ * ‖x j-y j‖)^2 ≤
      (∑' j, ‖A i j‖^2) * ‖x-y‖^2 := by
    have estimate := (p125_l22 (squareRow energy i) (x-y)).2
    have square := pow_le_pow_left₀ (by positivity) estimate 2
    rw [mul_pow, ← (squareSum (squareRow energy i)).tsum_eq] at square
    exact square
  have summed := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) major
    (energy.2.summable.mul_right (‖x-y‖^2))
  rw [dist_eq_norm, p126_l07]
  refine hasSum_le (fun i => ?_) (squareSum (p126_l02 energy (x-y))) summed.hasSum
  have absolute := (summableRow (squareRow energy i) (x-y)).norm
  have bound := norm_tsum_le_tsum_norm absolute
  simp only [norm_mul] at bound
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2
abbrev InfiniteSquaredRowTriangle := @p126_l08

theorem p126_l09 (energy : MatrixSquareSum A k) (c x y : SquareColumn) :
    dist (p126_l05 energy c x) (p126_l05 energy c y)^2 ≤ k^2 * dist x y^2 := by
  rw [dist_eq_norm, p126_l07, dist_eq_norm]
  exact hasSum_le (fun i => p125_l27 (squareRow energy i) (x-y))
    (squareSum (p126_l02 energy (x-y))) (energy.2.mul_right _)
abbrev DoubleSeriesEstimate := @p126_l09

theorem p126_l10 (energy : MatrixSquareSum A k) (nonneg : 0 ≤ k) (c x y : SquareColumn) :
    dist (p126_l05 energy c x) (p126_l05 energy c y) ≤ k * dist x y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact p126_l09 energy c x y
abbrev SquareImageBound := @p126_l10

theorem p126_l11 (energy : MatrixSquareSum A k) (small : k^2 < 1) (c : SquareColumn) :
    ∃! x : SquareColumn, InfiniteSystem A c x := by
  have criterion (x : SquareColumn) : InfiniteSystem A c x ↔ p126_l05 energy c x = x := by
    rw [matrixFixedCriterion (p126_l02_b energy x)]
    constructor
    · intro same
      apply lp.ext
      exact same
    · intro same
      exact congrArg (fun z : SquareColumn => (z : ℕ → ℂ)) same
  simp_rw [criterion]
  apply globalFixed (abs_nonneg k) (by nlinarith [sq_abs k])
  intro x y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  exact p126_l09 energy c x y
abbrev UniqueSquareColumnSolution := @p126_l11

end Copson.MetricSpaces.Chapter08
