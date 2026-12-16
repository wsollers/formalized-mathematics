import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Alternation
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.TupleSign
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

def definition_10_14 (k n : ℕ) := {I : Fin k → Fin n // StrictMono I}
noncomputable abbrev IncreasingIndex := @definition_10_14

theorem definition_10_14_count (k n : ℕ) :
    Fintype.card {I : Fin k → Fin n // StrictMono I} = n.choose k := by
  let e : {I : Fin k → Fin n // StrictMono I} ≃ {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun I => ⟨Finset.univ.image I.val,by
        rw [Finset.card_image_of_injective _ I.property.injective]
        simp⟩
      invFun := fun s => ⟨s.val.orderEmbOfFin s.property,(s.val.orderEmbOfFin s.property).strictMono⟩
      left_inv := fun I => Subtype.ext (Finset.orderEmbOfFin_unique _
        (fun i => Finset.mem_image_of_mem I.val (Finset.mem_univ i)) I.property).symm
      right_inv := fun s => Subtype.ext (Finset.image_orderEmbOfFin_univ _ _) }
  rw [Fintype.card_congr e,Fintype.card_finset_len,Fintype.card_fin]
noncomputable abbrev BasicFormCount := @definition_10_14_count

theorem definition_10_14_sort (I : Fin k → Fin n) (h : Injective I) :
    StrictMono (I ∘ Tuple.sort I) :=
  (Tuple.monotone_sort I).strictMono_of_injective (h.comp (Tuple.sort I).injective)
noncomputable abbrev SortFormIndices := @definition_10_14_sort

def definition_10_14_sign (I : Fin k → Fin n) : ℤ :=
  Chapter09.definition_9_33 (fun j => (I j).val)
noncomputable abbrev IndexSignature := @definition_10_14_sign

theorem definition_10_14_positive (I : Fin k → Fin n) (h : StrictMono I) :
    definition_10_14_sign I = 1 := by
  unfold definition_10_14_sign Chapter09.definition_9_33
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j hji
  have q : (I i).val < (I j).val := h (Finset.mem_Ioi.mp hji)
  exact Int.sign_eq_one_of_pos (by dsimp only; omega)
noncomputable abbrev IncreasingSignature := @definition_10_14_positive

theorem definition_10_14_epsilon (I : Fin k → Fin n) (h : Injective I) :
    definition_10_14_sign I = (Equiv.Perm.sign (Tuple.sort I).symm : ℤ) := by
  have a := Chapter09.helper_sign_perm (fun j => ((I ∘ Tuple.sort I) j).val)
    (Tuple.sort I).symm
  change Chapter09.definition_9_33 _ = _ * definition_10_14_sign (I ∘ Tuple.sort I) at a
  rw [definition_10_14_positive _ (definition_10_14_sort I h),mul_one] at a
  simpa [definition_10_14_sign,Function.comp_def] using a
noncomputable abbrev SortingSign := @definition_10_14_epsilon

theorem definition_10_14_order (I : Fin k → Fin n) {u : R k} (p : DifferentiableAt ℝ Φ u) :
    J I Φ u = (definition_10_14_sign I : ℝ) * J (I ∘ Tuple.sort I) Φ u := by
  by_cases h : Injective I
  · rw [definition_10_14_epsilon I h]
    simpa [Function.comp_def] using
      definition_10_13_permute (I ∘ Tuple.sort I) (Tuple.sort I).symm p
  have z : definition_10_14_sign I = 0 := by
    apply Chapter09.definition_9_33_zero
    exact fun e => h fun _ _ a => e (by simp [a])
  simp [definition_10_13_repeated I h p,z]
noncomputable abbrev OrderedJacobian := @definition_10_14_order

def definition_10_14_standard (A : (Fin k → Fin n) → (R n) → ℝ)
    (L : Fin k → Fin n) (x : R n) :=
  ∑ I : Fin k → Fin n, if I ∘ Tuple.sort I = L then (definition_10_14_sign I : ℝ) * A I x else 0
noncomputable abbrev StandardPresentation := @definition_10_14_standard

theorem definition_10_14_increasing (A : (Fin k → Fin n) → (R n) → ℝ)
    (L : Fin k → Fin n) (h : ¬StrictMono L) :
    definition_10_14_standard A L = 0 := by
  funext x
  unfold definition_10_14_standard
  apply Finset.sum_eq_zero
  intro I _
  split
  next e =>
    have b : ¬Injective I := fun t => h (e ▸ definition_10_14_sort I t)
    have z : definition_10_14_sign I = 0 := by
      apply Chapter09.definition_9_33_zero
      exact fun f => b fun _ _ a => f (by simp [a])
    simp [z]
  rfl
noncomputable abbrev StandardUsesIncreasingIndices := @definition_10_14_increasing

theorem definition_10_14_continuous (c : ∀ I, ContinuousOn (A I) E) (L : Fin k → Fin n) :
    ContinuousOn (definition_10_14_standard A L) E := by
  unfold definition_10_14_standard
  apply continuousOn_finsetSum
  intro I _
  by_cases e : I ∘ Tuple.sort I = L
  · simpa only [e,if_true] using!
      (continuousOn_const (c := (definition_10_14_sign I : ℝ))).mul (c I)
  simp [e,continuousOn_const]
noncomputable abbrev StandardCoefficientsContinuous := @definition_10_14_continuous

theorem definition_10_14_equal (A : (Fin k → Fin n) → (R n) → ℝ) :
    definition_10_13 E A (definition_10_14_standard A) := by
  intro D Φ d _ p
  apply setIntegral_congr_fun (definition_10_10_compact d).measurableSet
  intro u hu
  simp only [definition_10_14_standard,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro I _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [definition_10_14_order I ((p u hu).differentiableAt one_ne_zero)]
  ring
noncomputable abbrev StandardFormAgreement := @definition_10_14_equal

theorem definition_10_14_multiplicity (I : Fin k → Fin n) (h : StrictMono I) :
    Fintype.card {L : Fin k → Fin n // L ∘ Tuple.sort L = I} = Nat.factorial k := by
  let e : Equiv.Perm (Fin k) ≃ {L : Fin k → Fin n // L ∘ Tuple.sort L = I} :=
    { toFun := fun σ => ⟨I ∘ σ,by
        have m : Monotone ((I ∘ σ) ∘ σ.symm) := by simpa [Function.comp_def] using h.monotone
        simpa [Function.comp_def] using Tuple.unique_monotone (Tuple.monotone_sort (I ∘ σ)) m⟩
      invFun := fun L => (Tuple.sort L.val).symm
      left_inv := by
        intro σ
        dsimp only
        have q : I ∘ σ ∘ Tuple.sort (I ∘ σ) = I := by
          have m : Monotone ((I ∘ σ) ∘ σ.symm) := by simpa [Function.comp_def] using h.monotone
          simpa [Function.comp_def] using Tuple.unique_monotone (Tuple.monotone_sort (I ∘ σ)) m
        apply Equiv.ext
        intro i
        apply h.injective
        simpa [Function.comp_def] using
          (congrFun q ((Tuple.sort (I ∘ σ)).symm i)).symm
      right_inv := by
        rintro ⟨L,b⟩
        apply Subtype.ext
        change I ∘ (Tuple.sort L).symm = L
        rw [← b]
        simp [Function.comp_def] }
  rw [← Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]
noncomputable abbrev TupleMultiplicity := @definition_10_14_multiplicity

theorem definition_10_14_examples {u : R 4} {v : R 3} {P : (R 4) → R 5} {Q : (R 3) → R 4}
    (p : DifferentiableAt ℝ P u) (q : DifferentiableAt ℝ Q v) :
    J ![0,4,2,1] P u = -J ![0,1,2,4] P u ∧
    J ![3,1,2] Q v = J ![1,2,3] Q v := by
  have a : (![0,4,2,1] : Fin 4 → Fin 5) = ![0,1,2,4] ∘ Equiv.swap 1 3 := by
    funext i; fin_cases i <;> rfl
  have b : (![3,1,2] : Fin 3 → Fin 4) =
      (![1,2,3] ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [a,b,definition_10_13_permute _ _ p,definition_10_13_permute _ _ q,
    definition_10_13_permute _ _ q]
  simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
noncomputable abbrev BasicFormSigns := @definition_10_14_examples

theorem definition_10_14_example {u : R 2} {P : (R 2) → R 3}
    (p : DifferentiableAt ℝ P u) (x : R 3) :
    x 0 * J ![1,0] P u - x 1 * J ![2,1] P u + x 2 * J ![1,2] P u + J ![0,1] P u =
      (1 - x 0) * J ![0,1] P u + (x 1 + x 2) * J ![1,2] P u := by
  have e (i j : Fin 3) : J ![i,j] P u = -J ![j,i] P u := by
    have a : ![i,j] = ![j,i] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext k; fin_cases k <;> rfl
    rw [a,definition_10_13_permute _ _ p]
    simp [Equiv.Perm.sign_swap zero_ne_one]
  rw [e 1 0,e 2 1]
  ring
noncomputable abbrev CollectedTwoForm := @definition_10_14_example

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
