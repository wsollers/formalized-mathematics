import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SmoothChains

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function
local notation "R" n:max => Fin n → ℝ
variable {n k : ℕ}
local notation "S" => definition_10_26_simplex
local notation "B" => definition_10_30_total

theorem exercise_10_16 (p : Fin (k+3) → R n) (f : (Fin (k+1) → R n) → ℝ) :
    (∑ i : Fin (k+3), ∑ j : Fin (k+2), (-1:ℝ)^i.val * (-1:ℝ)^j.val *
      f ((p ∘ i.succAbove) ∘ j.succAbove)) = 0 := by
  let τ := fun z : Fin (k+3) × Fin (k+2) => (z.1.succAbove z.2,z.2.predAbove z.1)
  have e : Involutive τ := fun z => Prod.ext
    (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
  let g := fun z : Fin (k+3) × Fin (k+2) =>
    (-1:ℝ)^z.1.val * (-1:ℝ)^z.2.val * f ((p ∘ z.1.succAbove) ∘ z.2.succAbove)
  have a (z) : g (τ z) = -g z := by
    rcases z with ⟨i,j⟩
    have h : (p ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (p ∘ i.succAbove) ∘ j.succAbove :=
      funext fun r => congrArg p (Fin.succAbove_succAbove_succAbove_predAbove i j r)
    dsimp only [g,τ]
    rw [h]
    rcases le_or_gt i j.castSucc with l|l
    · rw [Fin.succAbove_of_le_castSucc _ _ l,Fin.predAbove_of_le_castSucc _ _ l]
      simp only [Fin.val_succ,pow_succ]
      ring <;> rfl
    rw [Fin.succAbove_of_castSucc_lt _ _ l,Fin.predAbove_of_castSucc_lt _ _ l]
    have b := congrArg Fin.val (Fin.succ_pred i (Fin.ne_zero_of_lt l))
    rw [Fin.val_succ] at b
    rw [Fin.val_castSucc]
    conv_rhs => rw [← b,pow_succ]
    ring
  have t : (∑ z, g (τ z)) = ∑ z, g z := Equiv.sum_comp (e.toPerm) g
  simp_rw [a,Finset.sum_neg_distrib] at t
  have q : ∑ z, g z = 0 := by linarith
  rw [Fintype.sum_prod_type] at q
  exact q
noncomputable abbrev AffineBoundarySquared := @exercise_10_16

def helper_signed_sum {X : Type*} (C : List (ℤˣ × X)) (f : X → ℝ) :=
  (C.map fun z => ((z.1 : ℤ) : ℝ) * f z.2).sum
noncomputable abbrev SignedChainEvaluation := @helper_signed_sum

theorem helper_boundary_sum (C : List (ℤˣ × ((R (k+1)) → R n))) (f : ((R k) → R n) → ℝ) :
    helper_signed_sum (B C) f =
    helper_signed_sum C (fun T => ∑ i : Fin (k+2), (-1:ℝ)^i.val * f (T ∘ definition_10_30_face i)) := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    unfold helper_signed_sum definition_10_30_total at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    rw [definition_10_30_boundary,List.map_ofFn,List.map_ofFn,List.sum_ofFn,Finset.mul_sum]
    simp [mul_assoc]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show ((((-1:ℤˣ)^i.val : ℤˣ) : ℤ) : ℝ) = (-1:ℝ)^i.val by
        change (((-1:ℤ)^i.val : ℤ) : ℝ) = _
        push_cast; rfl]
noncomputable abbrev EvaluateOrientedFaces := @helper_boundary_sum

theorem exercise_10_16_chain (C : List (ℤˣ × ((R (k+2)) → R n))) (f : ((R k) → R n) → ℝ) :
    helper_signed_sum (B (B C)) f = 0 := by
  rw [helper_boundary_sum,helper_boundary_sum]
  have e (T : (R (k+2)) → R n) :
      (∑ i : Fin (k+3), (-1:ℝ)^i.val *
        ∑ j : Fin (k+2), (-1:ℝ)^j.val *
          f ((T ∘ definition_10_30_face i) ∘ definition_10_30_face j)) = 0 := by
    simp_rw [Finset.mul_sum,← mul_assoc,comp_assoc]
    have b (i : Fin (k+3)) (j : Fin (k+2)) :
        definition_10_30_face i ∘ definition_10_30_face j =
        S ((helper_vertices (k+2) ∘ i.succAbove) ∘ j.succAbove) :=
      definition_10_30_restrict _ _
    simp_rw [b]
    exact exercise_10_16 (helper_vertices (k+2)) (fun p => f (T ∘ S p))
  induction C with
  | nil => rfl
  | cons a C ih => simp only [helper_signed_sum,List.map_cons,List.sum_cons,e,mul_zero,zero_add] at *; exact ih
noncomputable abbrev ChainBoundarySquared := @exercise_10_16_chain

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
