import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.TaylorSegment
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Multiplicity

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

open Finset

def exercise_9_30_order (r : Fin n → ℕ) :=
  (List.finRange n).flatMap fun i => List.replicate (r i) i
noncomputable abbrev SortedDerivativeIndices := @exercise_9_30_order

theorem helper_sorted_count (r : Fin n → ℕ) (i : Fin n) :
    (exercise_9_30_order r).count i = r i := by
  have H (l : List (Fin n)) :
      (l.flatMap (fun j => List.replicate (r j) j)).count i = l.count i * r i := by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : a = i
      · subst a
        simp [List.count_cons,ih,add_mul,add_comm]
      simp [List.count_cons,ih,List.count_replicate,h,Ne.symm h]
  rw [exercise_9_30_order,H,List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i),one_mul]
noncomputable abbrev SortedCount := @helper_sorted_count

theorem exercise_9_30_card (r : Fin n → ℕ) (h : ∑ i, r i = k) :
    ((univ.filter (fun j : Fin k → Fin n => exercise_9_30_counts j = r)).card : ℝ) *
      ∏ i, ((r i).factorial : ℝ) = (k.factorial : ℝ) := by
  have e := exercise_9_30_weight (fun _ => 1) r h
  rw [← sum_filter] at e
  simp only [prod_const_one,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,one_pow] at e
  rw [e,mul_comm,← Nat.cast_prod,← Nat.cast_mul,Nat.multinomial_spec,h]
noncomputable abbrev MultiplicityFactorial := @exercise_9_30_card

theorem exercise_9_30_regroup (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ k g s) (v : E n) :
    (k.factorial : ℝ)⁻¹ * exercise_9_30_sum k g x v =
      ∑ r ∈ piAntidiag (univ : Finset (Fin n)) k,
        (P (exercise_9_30_order r) g x / ∏ i, ((r i).factorial : ℝ)) *
          ∏ i, v i ^ r i := by
  let W := fun j : Fin k → Fin n => P (List.ofFn j) g x * ∏ i, v (j i)
  let S := piAntidiag (univ : Finset (Fin n)) k
  have h : ∀ j : Fin k → Fin n, exercise_9_30_counts j ∈ S := by
    intro j
    simp [S,exercise_9_30_total]
  have H : exercise_9_30_sum k g x v =
      ∑ r ∈ S, ∑ j : Fin k → Fin n, if exercise_9_30_counts j = r then W j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => by simp [h,W])
  rw [H,mul_sum]
  apply sum_congr rfl
  intro r hr
  have a := (mem_piAntidiag.mp hr).1
  have b : (∑ j : Fin k → Fin n, if exercise_9_30_counts j = r then W j else 0) =
      P (exercise_9_30_order r) g x * ((Nat.multinomial univ r : ℝ) * ∏ i, v i ^ r i) := by
    rw [← exercise_9_30_weight (fun i => v i) r a,mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs with e
    · have p : (List.ofFn j).Perm (exercise_9_30_order r) := by
        apply List.perm_iff_count.mpr
        intro i
        rw [← exercise_9_30_count,e,helper_sorted_count]
      exact congrArg (fun z => z * ∏ i, v (j i)) (exercise_9_29 hs p (by simpa) hx)
    simp
  have fac : (k.factorial : ℝ) =
      (∏ i, ((r i).factorial : ℝ)) * (Nat.multinomial univ r : ℝ) := by
    rw [← Nat.cast_prod,← Nat.cast_mul,Nat.multinomial_spec,a]
  have e : (Nat.multinomial univ r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos univ r).ne'
  rw [b,fac]
  field_simp
noncomputable abbrev RegroupMultiplicity := @exercise_9_30_regroup

theorem exercise_9_30_multiindex (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ m g s)
    (v : E n) :
    exercise_9_30_polynomial m g x v =
      ∑ k ∈ Finset.range (m+1), ∑ r ∈ piAntidiag (univ : Finset (Fin n)) k,
        (P (exercise_9_30_order r) g x / ∏ i, ((r i).factorial : ℝ)) *
          ∏ i, v i ^ r i := by
  apply sum_congr rfl
  intro k hk
  exact exercise_9_30_regroup hs hx (C.of_le (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))) v
noncomputable abbrev TaylorMultiIndex := @exercise_9_30_multiindex

theorem exercise_9_30_triple (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ 3 g s)
    (v : E n) (i j : Fin n) :
    P [i,i,j] g x * v i * v i * v j + P [i,j,i] g x * v i * v j * v i +
      P [j,i,i] g x * v j * v i * v i = 3 * P [i,i,j] g x * v i ^ 2 * v j := by
  have p : [i,j,i].Perm [i,i,j] := (List.Perm.swap i j []).cons i
  have q : [j,i,i].Perm [i,i,j] := (List.Perm.swap i j [i]).trans p
  rw [exercise_9_29 hs p (by simpa) hx,exercise_9_29 hs q (by simpa) hx]
  ring
noncomputable abbrev ThreeRepeatedTerms := @exercise_9_30_triple

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
