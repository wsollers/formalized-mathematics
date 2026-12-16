import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Leibniz

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
variable {n k p q : ℕ}
local notation "R" n:max => Fin n → ℝ

theorem exercise_10_14 (I : Fin k → Fin n) (h : Injective I) :
    (Equiv.Perm.sign (Tuple.sort I).symm : ℤ) =
    Chapter09.definition_9_33 (fun i => (I i).val) :=
  (definition_10_14_epsilon I h).symm
noncomputable abbrev SortingParityFormula := @exercise_10_14

def helper_flip_blocks (p q : ℕ) : Equiv.Perm (Fin (p+q)) :=
  finAddFlip.trans (finCongr (Nat.add_comm q p))
noncomputable abbrev ExchangeIndexBlocks := @helper_flip_blocks

theorem helper_flip_sign (p q : ℕ) :
    (Equiv.Perm.sign (helper_flip_blocks p q) : ℤ) = (-1 : ℤ)^(p*q) := by
  let σ := helper_flip_blocks p q
  let U := fun i : Fin p => σ (Fin.castAdd q i)
  let V := fun j : Fin q => σ (Fin.natAdd p j)
  have a (i : Fin p) : (U i).val = q+i.val := by simp [U,σ,helper_flip_blocks,Nat.add_comm]
  have b (j : Fin q) : (V j).val = j.val := by simp [V,σ,helper_flip_blocks]
  have u : StrictMono U := by intro i j h; rw [Fin.lt_def,a,a]; exact Nat.add_lt_add_left h _
  have v : StrictMono V := by intro i j h; rw [Fin.lt_def,b,b]; exact h
  have c (i : Fin p) (j : Fin q) : V j < U i := by rw [Fin.lt_def,b,a]; omega
  have e : Fin.append U V = ⇑σ := by
    funext i
    cases i using Fin.addCases <;> simp [U,V]
  have z := definition_10_16_sign u v (fun i j => (c i j).ne')
  rw [e,definition_10_16_count] at z
  simp only [c,Finset.filter_true,Finset.card_univ,Fintype.card_fin,Finset.sum_const,
    smul_eq_mul] at z
  have w := Chapter09.helper_sign_perm (fun i : Fin (p+q) => (i.val : ℤ)) σ
  change definition_10_14_sign σ = _ * definition_10_14_sign (id : Fin (p+q) → _) at w
  rw [definition_10_14_positive _ strictMono_id,mul_one] at w
  exact w.symm.trans z
noncomputable abbrev BlockExchangeParity := @helper_flip_sign

theorem exercise_10_15 {E : Set (R n)} (a : (Fin p → Fin n) → (R n) → ℝ)
    (b : (Fin q → Fin n) → (R n) → ℝ) :
    definition_10_13 E (definition_10_17 a b)
      (fun I x => (-1:ℝ)^(p*q) * definition_10_17 b a (I ∘ Fin.cast (Nat.add_comm q p)) x) := by
  intro D Φ h _ z
  apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
  intro u hu
  let σ := helper_flip_blocks p q
  let τ : Equiv.Perm (Fin (p+q) → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  let G (I : Fin (p+q) → Fin n) := definition_10_17 a b I (Φ u) * definition_10_11_jacobian I Φ u
  refine (Equiv.sum_comp τ G).symm.trans ?_
  apply Finset.sum_congr rfl
  intro I _
  change definition_10_17 a b (I ∘ σ) (Φ u) * definition_10_11_jacobian (I ∘ σ) Φ u = _
  rw [definition_10_13_permute _ _ ((z u hu).differentiableAt one_ne_zero),helper_flip_sign]
  push_cast
  simp only [definition_10_17,comp_def,σ,helper_flip_blocks,Equiv.trans_apply,
    finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,finCongr_apply]
  ring
noncomputable abbrev GradedWedgeCommutation := @exercise_10_15

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
