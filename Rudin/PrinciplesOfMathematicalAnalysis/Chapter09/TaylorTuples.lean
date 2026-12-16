import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Higher
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Taylor

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

local notation "D" => exercise_9_29_partial
local notation "P" => exercise_9_29_iterated

theorem exercise_9_30_ordered (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ k g s)
    (j : Fin k → Fin n) :
    iteratedFDeriv ℝ k g x (fun i => vec (j i)) = P (List.ofFn j) g x := by
  induction k generalizing x with
  | zero => simp [exercise_9_29_iterated]
  | succ k ih =>
    have h := (C.contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    have e : (fun z => iteratedFDeriv ℝ k g z (fun i => vec (Fin.tail j i))) =ᶠ[𝓝 x]
        P (List.ofFn (Fin.tail j)) g := by
      filter_upwards [hs.mem_nhds hx] with z hz
      exact ih hz (C.of_le (by exact_mod_cast Nat.le_succ k)) _
    rw [List.ofFn_succ]
    have u := (h.hasFDerivAt.continuousMultilinear_apply_const
      (fun i => vec (Fin.tail j i))).hasLineDerivAt (vec (j 0))
    exact u.lineDeriv.symm.trans e.lineDeriv_eq
noncomputable abbrev OrderedPartialEvaluation := @exercise_9_30_ordered

theorem exercise_9_30_line {a v : E n} {t : ℝ} (hs : IsOpen s) (ht : a+t • v ∈ s)
    (C : ContDiffOn ℝ k g s) :
    iteratedDeriv k (fun u : ℝ => g (a+u • v)) t =
      iteratedFDeriv ℝ k g (a+t • v) (fun _ => v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h := (C.contDiffAt (hs.mem_nhds ht)).differentiableAt_iteratedFDeriv
      (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    have l : Continuous (fun u : ℝ => a+u • v) := by fun_prop
    have e : iteratedDeriv k (fun u : ℝ => g (a+u • v)) =ᶠ[𝓝 t]
        fun u => iteratedFDeriv ℝ k g (a+u • v) (fun _ => v) := by
      filter_upwards [(l.tendsto t).eventually (hs.mem_nhds ht)] with z hz
      exact ih hz (C.of_le (by exact_mod_cast Nat.le_succ k))
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (helper_line_at (p := a) (t := t) ((h.hasFDerivAt.continuousMultilinear_apply_const
      (fun _ => v)).hasLineDerivAt v)).deriv
noncomputable abbrev DerivativeOnSegment := @exercise_9_30_line

def exercise_9_30_sum (k : ℕ) (f : E n → ℝ) (a v : E n) :=
  ∑ j : Fin k → Fin n, P (List.ofFn j) f a * ∏ i, v (j i)
noncomputable abbrev OrderedTaylorSum := @exercise_9_30_sum

theorem exercise_9_30_expansion (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ k g s)
    (v : E n) : iteratedFDeriv ℝ k g x (fun _ => v) = exercise_9_30_sum k g x v := by
  let L := iteratedFDeriv ℝ k g x
  calc
    _ = L (fun _ => ∑ i, v i • vec i) := by rw [definition_9_1_standard]
    _ = ∑ j : Fin k → Fin n, L (fun i => v (j i) • vec (j i)) :=
      L.map_sum (fun _ i => v i • vec i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [L.map_smul_univ (fun i => v (j i)) (fun i => vec (j i)),smul_eq_mul,mul_comm]
      rw [← exercise_9_30_ordered hs hx C]
noncomputable abbrev MultilinearExpansion := @exercise_9_30_expansion

theorem exercise_9_30 {a v : E n} {t : ℝ} (hs : IsOpen s) (ht : a+t • v ∈ s)
    (C : ContDiffOn ℝ k g s) :
    iteratedDeriv k (fun u : ℝ => g (a+u • v)) t = exercise_9_30_sum k g (a+t • v) v :=
  (exercise_9_30_line hs ht C).trans (exercise_9_30_expansion hs ht C v)
noncomputable abbrev MultivariateTaylor := @exercise_9_30

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
