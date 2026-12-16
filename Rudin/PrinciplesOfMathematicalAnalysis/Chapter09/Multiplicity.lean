import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Finset AddMonoidAlgebra
variable {k n : ℕ}

def exercise_9_30_counts (j : Fin k → Fin n) : Fin n → ℕ :=
  ∑ i, Pi.single (j i) 1
noncomputable abbrev TupleMultiplicities := @exercise_9_30_counts

theorem exercise_9_30_count (j : Fin k → Fin n) (a : Fin n) :
    exercise_9_30_counts j a = (List.ofFn j).count a := by
  induction k with
  | zero => simp [exercise_9_30_counts]
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,← ih (fun i => j i.succ)]
    simp only [exercise_9_30_counts,Fin.sum_univ_succ,Pi.add_apply,Fin.tail_def]
    rw [Pi.single_apply,add_comm]
    simp only [beq_iff_eq]
    split_ifs <;> first | rfl | contradiction | exact False.elim (by solve_by_elim [Eq.symm])
noncomputable abbrev CountInTuple := @exercise_9_30_count

theorem exercise_9_30_total (j : Fin k → Fin n) : ∑ i, exercise_9_30_counts j i = k := by
  simp only [exercise_9_30_counts,sum_apply]
  rw [sum_comm]
  simp [Pi.single_apply]
noncomputable abbrev TotalMultiplicity := @exercise_9_30_total

theorem exercise_9_30_weight (v : Fin n → ℝ) (r : Fin n → ℕ) (hr : ∑ i, r i = k) :
    (∑ j : Fin k → Fin n, if exercise_9_30_counts j = r then ∏ i, v (j i) else 0) =
      (Nat.multinomial univ r : ℝ) * ∏ i, v i ^ r i := by
  classical
  let X : Fin n → AddMonoidAlgebra ℝ (Fin n → ℕ) := fun i => single (Pi.single i 1) (v i)
  have e : (∑ j : Fin k → Fin n, ∏ i, X (j i)) =
      ∑ s ∈ piAntidiag univ k, (Nat.multinomial univ s : AddMonoidAlgebra ℝ (Fin n → ℕ)) *
        ∏ i, X i ^ s i := by
    rw [← sum_pow_eq_sum_piAntidiag]
    simpa using (sum_pow' univ X k).symm
  have H := congrArg (fun z : AddMonoidAlgebra ℝ (Fin n → ℕ) => z.coeff r) e
  simp only [coeff_sum,Finsupp.finsetSum_apply] at H
  have rmem : r ∈ piAntidiag univ k := by simp [mem_piAntidiag,hr]
  have K (s : Fin n → ℕ) : (∏ i, X i ^ s i) = single s (∏ i, v i ^ s i) := by
    simp only [X, AddMonoidAlgebra.single_pow]
    rw [prod_single]
    congr 1
    ext a
    simp [sum_apply,Pi.single_apply]
  have L (j : Fin k → Fin n) :
      (∏ i, X (j i)) = single (exercise_9_30_counts j) (∏ i, v (j i)) :=
    prod_single _ _ _
  simp only [L,K,← nsmul_eq_mul,coeff_smul_apply,coeff_single,Finsupp.single_apply] at H
  simpa [nsmul_eq_mul,mul_ite,rmem] using H
noncomputable abbrev WeightedMultiplicity := @exercise_9_30_weight

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
