import Bruckner.ElementaryRealAnalysis.Chapter10.PowerAlgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-! Exercise 10.6.6. Truncate the convolution equations through degree `k`
and take entry `(k,0)` of the adjugate of the triangular coefficient matrix. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Matrix
open Chapter03 (FormalProduct)

namespace PowerAlgebra

def lower (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j.val ≤ i.val then b (i.val - j.val) else 0

theorem lowerDet (b : ℕ → ℝ) (n : ℕ) : (lower b n).det = b 0 ^ n := by
  have h : (lower b n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    change (if j.val ≤ i.val then b (i.val - j.val) else 0) = 0
    rw [if_neg (not_le.mpr hij)]
  rw [Matrix.det_of_lowerTriangular _ h]
  simp [lower]

def unitCoeffs (k : ℕ) : ℝ := if k = 0 then 1 else 0

theorem unitSeries (D : Set ℝ) : RepresentsOn unitCoeffs 0 (fun _ => 1) D := by
  refine zeroSeries.mpr fun x _ => HasSum.tendsto_sum_nat ?_
  apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
  intro k
  by_cases hk : k = 0 <;> simp [unitCoeffs, hk]

theorem lowerSystem {b c : ℕ → ℝ} (h : FormalProduct b c = unitCoeffs) (k : ℕ) :
    lower b (k + 1) *ᵥ (fun i => c i.val) = Pi.single 0 1 := by
  rw [Chapter03.SeriesProduct.comm] at h
  funext i
  let w (j : ℕ) := (if j ≤ i.val then b (i.val - j) else 0) * c j
  change (∑ j : Fin (k + 1), w j.val) = (Pi.single 0 1 : Fin (k + 1) → ℝ) i
  calc
    _ = ∑ j ∈ Finset.range (k + 1), w j := Fin.sum_univ_eq_sum_range w _
    _ = ∑ j ∈ Finset.range (i.val + 1), w j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
      intro j _ hj
      have hj' : ¬ j ≤ i.val := fun e => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le e))
      simp [w, hj']
    _ = FormalProduct c b i.val := by
      unfold FormalProduct Chapter03.definition_3_51
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [w, if_pos hj', mul_comm]
    _ = unitCoeffs i.val := congrFun h _
    _ = (Pi.single 0 1 : Fin (k + 1) → ℝ) i := by
      by_cases hi : i = 0
      · subst i; simp [unitCoeffs]
      · have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
        simp [unitCoeffs, hn, Pi.single_apply, hi, Ne.symm hi]

end PowerAlgebra

open PowerAlgebra

/-- Row `i` starts at `b (i+1)`, the diagonal is `b 1`, the first
superdiagonal is `b 0`, and all entries farther right vanish. -/
def exercise_10_6_6_matrix (b : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if j.val ≤ i.val + 1 then b (i.val + 1 - j.val) else 0

abbrev ReciprocalCoefficientMinor := exercise_10_6_6_matrix

theorem exercise_10_6_6 {b c : ℕ → ℝ} {g : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hg : RepresentsOn b 0 g (Ioo (-r) r)) (hb : b 0 ≠ 0)
    (hc : RepresentsOn c 0 (fun x => 1 / g x) (Ioo (-r) r)) (k : ℕ) :
    c k = (-1 : ℝ) ^ k / b 0 ^ (k + 1) * (ReciprocalCoefficientMinor b k).det := by
  have hs := lowerSystem (p647_l36 hr (unitSeries _) hg hb hc) k
  have hv : (lower b (k + 1)).adjugate *ᵥ (lower b (k + 1) *ᵥ (fun i => c i.val)) =
      (lower b (k + 1)).adjugate *ᵥ Pi.single 0 1 :=
    congrArg (fun v => (lower b (k + 1)).adjugate *ᵥ v) hs
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single_one, lowerDet] at hv
  have he : b 0 ^ (k + 1) * c k = (lower b (k + 1)).adjugate (Fin.last k) 0 :=
    congrFun hv (Fin.last k)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, Fin.val_last, zero_add,
    Fin.succAbove_zero, Fin.succAbove_last] at he
  rw [div_mul_eq_mul_div₀, eq_div_iff (pow_ne_zero _ hb), mul_comm (c k)]
  exact he

abbrev DeterminantFormulaForReciprocalCoefficients := @exercise_10_6_6

end Bruckner.ElementaryRealAnalysis.Chapter10
