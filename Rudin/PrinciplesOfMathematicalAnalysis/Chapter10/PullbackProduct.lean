import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Pullback

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {m p q : ℕ} {T : (R n) → R m}
variable {a b : (Fin k → Fin m) → (R m) → ℝ}
local notation "df" => definition_10_18_df
local notation "wedge" => definition_10_17

local notation "pb" => definition_10_21

theorem theorem_10_22_a (T : (R n) → R m) (a b : (Fin k → Fin m) → (R m) → ℝ) :
    pb T (a+b) = pb T a + pb T b := by
  funext L x
  simp [definition_10_21,add_mul,Finset.sum_add_distrib]
noncomputable abbrev PullbackAddition := @theorem_10_22_a

theorem theorem_10_22_basic (T : (R n) → R m) (I : Fin k → Fin m) (L : Fin k → Fin n) (x : R n) :
    pb T (definition_10_13_term I 1) L x =
      ∏ i, df (fun y => T y (I i)) (fun _ => L i) x := by
  simp [definition_10_21,definition_10_13_term,ite_mul]
noncomputable abbrev BasicPullback := @theorem_10_22_basic

theorem theorem_10_22_b (T : (R n) → R m)
    (a : (Fin p → Fin m) → (R m) → ℝ) (b : (Fin q → Fin m) → (R m) → ℝ) :
    pb T (wedge a b) = wedge (pb T a) (pb T b) := by
  let e : ((Fin p → Fin m) × (Fin q → Fin m)) ≃ (Fin (p+q) → Fin m) :=
    { toFun := fun z => Fin.append z.1 z.2
      invFun := fun L => (L ∘ Fin.castAdd q, L ∘ Fin.natAdd p)
      left_inv := by intro z; simp [Function.comp_def]
      right_inv := by intro L; exact Fin.append_castAdd_natAdd }
  funext L x
  change pb T (wedge a b) L x =
    pb T a (L ∘ Fin.castAdd q) x * pb T b (L ∘ Fin.natAdd p) x
  simp only [definition_10_21,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv e
  rintro ⟨I,K⟩
  simp [e,Fin.prod_univ_add,definition_10_17_pair]
  <;> ring
noncomputable abbrev PullbackProduct := @theorem_10_22_b

theorem theorem_10_22_df {f : (R m) → ℝ} {x : R n}
    (c : DifferentiableAt ℝ f (T x)) (h : DifferentiableAt ℝ T x) (L : Fin 1 → Fin n) :
    df (f ∘ T) L x = pb T (df f) L x := by
  let z := fderiv ℝ T x (Pi.single (L 0) 1)
  have d (j : Fin m) : df (fun y => T y j) (fun _ => L 0) x = z j := by
    let r : (R m) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have eq : fderiv ℝ (fun y => T y j) x = r.comp (fderiv ℝ T x) :=
      (r.hasFDerivAt.comp x h.hasFDerivAt).fderiv
    rw [definition_10_18_df,eq]; rfl
  have b : ∑ j, z j • (Pi.single j (1:ℝ) : R m) = z := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  unfold definition_10_21
  simp only [Fin.prod_univ_one,d]
  rw [definition_10_18_df,fderiv_comp _ c h]
  change fderiv ℝ f (T x) z = _
  conv_lhs => arg 2; rw [← b]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)).symm
  intro j
  rw [mul_comm]
  rfl
noncomputable abbrev PullbackDifferential := @theorem_10_22_df

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
