import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Set
noncomputable section

open Equiv
variable {n : ℕ}

def definition_9_33 (u : Fin n → ℤ) : ℤ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, Int.sign (u j - u i)
noncomputable abbrev TupleSignature := @definition_9_33

theorem definition_9_33_values (u : Fin n → ℤ) :
    definition_9_33 u = 0 ∨ definition_9_33 u = 1 ∨ definition_9_33 u = -1 := by
  have L {α : Type} (s : Finset α) (f : α → ℤ)
      (h : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1) :
      (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s m ih =>
      rw [Finset.prod_insert m]
      rcases h i with e|e|e <;> rw [e] <;> rcases ih with a|a|a <;> simp [a]
  apply L
  intro i
  apply L
  intro j
  rcases lt_trichotomy (u j) (u i) with h|h|h
  · simp [Int.sign_eq_neg_one_of_neg (sub_neg.mpr h)]
  · simp [h]
  · simp [Int.sign_eq_one_of_pos (sub_pos.mpr h)]
noncomputable abbrev SignatureTrichotomy := @definition_9_33_values

theorem helper_sign_perm (u : Fin n → ℤ) (σ : Perm (Fin n)) :
    definition_9_33 (u ∘ σ) = (σ.sign : ℤ) * definition_9_33 u := by
  exact σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => Int.sign (u j - u i))
    (fun i j => by rw [← Int.sign_neg, neg_sub])
noncomputable abbrev PermutedSignature := @helper_sign_perm

theorem definition_9_33_swap (u : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    definition_9_33 (u ∘ swap i j) = -definition_9_33 u := by
  simp [helper_sign_perm, Perm.sign_swap h]
noncomputable abbrev SwapSignature := @definition_9_33_swap

theorem definition_9_33_zero (u : Fin n → ℤ) (h : ¬Function.Injective u) :
    definition_9_33 u = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,a⟩ := h
  have E : u ∘ swap i j = u := by
    funext k
    by_cases b : k = i
    · simp [b,e]
    by_cases c : k = j
    · simp [c,e]
    simp [swap_apply_of_ne_of_ne b c]
  have t := definition_9_33_swap u a
  rw [E] at t
  omega
noncomputable abbrev RepeatedSignature := @definition_9_33_zero

theorem definition_9_33_det (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ u : Fin n → Fin n,
      (definition_9_33 (fun i => (u i).val) : ℝ) * ∏ i, M i (u i) := by
  let v := fun i : Fin n => (i.val : ℤ)
  have p : definition_9_33 v = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro j hj
    exact Int.sign_eq_one_of_pos (sub_pos.mpr (by
      unfold v
      have a : i < j := Finset.mem_Ioi.mp hj
      exact_mod_cast (show i.val < j.val from a)))
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  apply Fintype.sum_of_injective (fun σ : Perm (Fin n) => ⇑σ) (fun _ _ => fun h => Equiv.ext (congrFun h))
  · intro u hu
    have q : ¬Function.Injective (v ∘ u) := fun h => hu
      ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp (h.of_comp)),rfl⟩
    change (definition_9_33 (v ∘ u) : ℝ) * _ = _
    rw [definition_9_33_zero _ q, Int.cast_zero, zero_mul]
  intro σ
  change _ = (definition_9_33 (v ∘ σ) : ℝ) * _
  simp [helper_sign_perm, p]
noncomputable abbrev AllTupleDeterminant := @definition_9_33_det

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
