import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.TestSurface

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {p q r : ℕ} {U : Fin p → Fin n} {V : Fin q → Fin n} {W : Fin r → Fin n}
local notation "sig" => definition_10_14_sign
local notation "ap" => Fin.append

def definition_10_16_count (U : Fin p → Fin n) (V : Fin q → Fin n) :=
  ∑ i, (Finset.univ.filter fun j => V j < U i).card
noncomputable abbrev CrossInversions := @definition_10_16_count

theorem helper_tuple_sign (U : Fin p → Fin n) :
    sig U = ∏ i, ∏ j, if i < j then Int.sign ((U j).val - ((U i).val : ℤ)) else 1 := by
  unfold definition_10_14_sign Chapter09.definition_9_33
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext
  simp
noncomputable abbrev PairwiseSignature := @helper_tuple_sign

theorem definition_10_16_cross (U : Fin p → Fin n) (V : Fin q → Fin n) :
    sig (ap U V) = sig U * sig V *
      ∏ i, ∏ j, Int.sign ((U i).val * (-1:ℤ) + (V j).val) := by
  have d (i : Fin p) (j : Fin q) : Fin.castAdd q i < Fin.natAdd p j := by
    change i.val < p + j.val; omega
  have e (i j : Fin p) : Fin.castAdd q i < Fin.castAdd q j ↔ i < j := Iff.rfl
  simp only [helper_tuple_sign,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    e,Fin.natAdd_lt_natAdd_iff,d,if_true,
    not_lt_of_ge (d _ _).le,if_false,Finset.prod_const_one,one_mul,Finset.prod_mul_distrib]
  simp only [mul_neg_one,sub_eq_add_neg,neg_add_eq_sub]
  <;> ac_rfl
noncomputable abbrev CrossSignature := @definition_10_16_cross

theorem definition_10_16_sign (u : StrictMono U) (v : StrictMono V)
    (b : ∀ i j, U i ≠ V j) :
    sig (ap U V) = (-1:ℤ) ^ definition_10_16_count U V := by
  rw [definition_10_16_cross,definition_10_14_positive _ u,definition_10_14_positive _ v,
    one_mul,one_mul,definition_10_16_count,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  have a := b i j
  split
  · apply Int.sign_eq_neg_one_of_neg; omega
  apply Int.sign_eq_one_of_pos; omega
noncomputable abbrev BasicWedgeSign := @definition_10_16_sign

theorem definition_10_16_repeated {i : Fin p} {j : Fin q} (h : U i = V j) :
    definition_10_13 E (definition_10_16 U V) 0 := by
  have a : ¬Injective (ap U V) := by
    intro f
    have e := f (show ap U V (Fin.castAdd q i) = ap U V (Fin.natAdd p j) by simp [h])
    have z : i.val = p + j.val := congrArg Fin.val e
    omega
  rw [definition_10_13_zero]
  intro D Φ d _ c
  simp [definition_10_16,definition_10_11_integral,definition_10_13_term,ite_mul]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  exact definition_10_13_repeated _ a ((c x hx).differentiableAt one_ne_zero)
noncomputable abbrev SharedIndexWedgeZero := @definition_10_16_repeated

theorem definition_10_16_sorted (u : StrictMono U) (v : StrictMono V)
    (b : ∀ i j, U i ≠ V j) {x : R (p+q)} {P : (R (p+q)) → R n}
    (h : DifferentiableAt ℝ P x) :
    J (ap U V) P x = (-1 : ℝ) ^ definition_10_16_count U V *
      J (ap U V ∘ Tuple.sort (ap U V)) P x := by
  rw [definition_10_14_order _ h,definition_10_16_sign u v b]
  push_cast
  rfl
noncomputable abbrev SortedWedge := @definition_10_16_sorted

theorem definition_10_16_assoc (U : Fin p → Fin n) (V : Fin q → Fin n) (W : Fin r → Fin n) :
    ap (ap U V) W = ap U (ap V W) ∘ Fin.cast (Nat.add_assoc p q r) :=
  Fin.append_assoc U V W
noncomputable abbrev BasicWedgeAssociativity := @definition_10_16_assoc

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
