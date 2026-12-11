import Halmos.NaiveSetTheory.Section23.Cantor

namespace Halmos.NaiveSetTheory.Section24
open Set Function
open scoped Cardinal
universe u

noncomputable abbrev definition_P102L020 (a b : Cardinal.{u}) := a+b
noncomputable abbrev CardinalAddition := definition_P102L020

theorem CardinalAdditionBridge {α : Type u} (A B : Set α) (h : Disjoint A B) :
    CardinalAddition #A #B = #(A ∪ B : Set α) := (Cardinal.mk_union_of_disjoint h).symm

theorem theorem_P102L022 {α β : Type u} (A B : Set α) (C D : Set β)
    (hAB : Disjoint A B) (hCD : Disjoint C D) (e : A ≃ C) (f : B ≃ D) :
    #(A ∪ B : Set α) = #(C ∪ D : Set β) := by
  rw [Cardinal.mk_union_of_disjoint hAB,Cardinal.mk_union_of_disjoint hCD,
    Cardinal.mk_congr e,Cardinal.mk_congr f]
abbrev CardinalAdditionIndependentOfRepresentatives := @theorem_P102L022

theorem prose_candidate_P102L024 (a b : Cardinal.{u}) : a+b=b+a := add_comm a b
abbrev CardinalAdditionCommutative := prose_candidate_P102L024
theorem theorem_P102L025 (a b c : Cardinal.{u}) : a+(b+c)=(a+b)+c := (add_assoc a b c).symm
abbrev CardinalAdditionAssociative := theorem_P102L025
theorem exercise_P103L011 {a b c d : Cardinal.{u}} (h : a≤b) (k : c≤d) : a+c≤b+d := add_le_add h k
abbrev CardinalAdditionMonotone := @exercise_P103L011

noncomputable abbrev definition_P103L017 {ι : Type u} (a : ι → Cardinal.{u}) := Cardinal.sum a
noncomputable abbrev CardinalIndexedSum := @definition_P103L017

theorem CardinalIndexedSumBridge {α ι : Type u} (A : ι → Set α)
    (h : Pairwise (fun i j => Disjoint (A i) (A j))) :
    CardinalIndexedSum (fun i => #(A i)) = #(⋃ i, A i) :=
  (Cardinal.mk_iUnion_eq_sum_mk h).symm

theorem EmptyCardinalSum : CardinalIndexedSum (fun _ : PEmpty.{u+1} => (0 : Cardinal.{u})) = 0 := by
  simp [CardinalIndexedSum,definition_P103L017]

theorem prose_candidate_P103L021 {ι : Type u} (A B : ι → Type u)
    (h : ∀ i, Nonempty (A i ≃ B i)) :
    CardinalIndexedSum (fun i => #(A i)) = CardinalIndexedSum (fun i => #(B i)) := by
  apply congrArg Cardinal.sum
  funext i
  exact Cardinal.mk_congr (Classical.choice (h i))
abbrev CardinalIndexedSumIndependentOfRepresentatives := @prose_candidate_P103L021

noncomputable abbrev prose_candidate_P103L022 (a b : Cardinal.{u}) := a*b
noncomputable abbrev CardinalMultiplication := prose_candidate_P103L022

theorem CardinalMultiplicationBridge (A B : Type u) : CardinalMultiplication #A #B = #(A × B) := by
  simp only [Cardinal.mk_prod,Cardinal.lift_id]

theorem theorem_P103L024 {A B C D : Type u} (e : A ≃ C) (f : B ≃ D) : #(A × B)=#(C × D) :=
  Cardinal.mk_congr (Equiv.prodCongr e f)
abbrev CardinalMultiplicationIndependentOfRepresentatives := @theorem_P103L024

theorem prose_candidate_P103L025 (I : Type u) (a : Cardinal.{u}) :
    CardinalIndexedSum (fun _ : I => a) = a * #I := by
  rw [CardinalIndexedSum,definition_P103L017,Cardinal.sum_const',mul_comm]
abbrev CardinalMultiplicationAsRepeatedSum := prose_candidate_P103L025

theorem theorem_P103L030 (a b : Cardinal.{u}) : a*b=b*a := mul_comm a b
abbrev CardinalMultiplicationCommutative := theorem_P103L030
theorem theorem_P103L030O02 (a b c : Cardinal.{u}) : a*(b*c)=(a*b)*c := (mul_assoc a b c).symm
abbrev CardinalMultiplicationAssociative := theorem_P103L030O02
theorem theorem_P103L031 (a b c : Cardinal.{u}) : a*(b+c)=a*b+a*c := mul_add a b c
abbrev CardinalMultiplicationDistributes := theorem_P103L031
theorem exercise_P103L033 {a b c d : Cardinal.{u}} (h : a≤b) (k : c≤d) : a*c≤b*d := mul_le_mul' h k
abbrev CardinalMultiplicationMonotone := @exercise_P103L033

noncomputable abbrev definition_P103L037 {ι : Type u} (a : ι → Cardinal.{u}) := Cardinal.prod a
noncomputable abbrev CardinalIndexedProduct := @definition_P103L037

theorem CardinalIndexedProductBridge {ι : Type u} (A : ι → Type u) :
    CardinalIndexedProduct (fun i => #(A i)) = #(∀ i, A i) := (Cardinal.mk_pi A).symm

theorem EmptyCardinalProduct : CardinalIndexedProduct (fun _ : PEmpty.{u+1} => (0 : Cardinal.{u})) = 1 := by
  simp [CardinalIndexedProduct,definition_P103L037]

theorem CardinalProductZeroBridge {ι : Type u} (a : ι → Cardinal.{u}) :
    CardinalIndexedProduct a = 0 ↔ ∃ i, a i=0 := Cardinal.prod_eq_zero a

theorem prose_candidate_P103L040 {ι : Type u} (A B : ι → Type u)
    (h : ∀ i, Nonempty (A i ≃ B i)) :
    CardinalIndexedProduct (fun i => #(A i)) = CardinalIndexedProduct (fun i => #(B i)) := by
  apply congrArg Cardinal.prod
  funext i
  exact Cardinal.mk_congr (Classical.choice (h i))
abbrev CardinalIndexedProductIndependentOfRepresentatives := @prose_candidate_P103L040

theorem exercise_P103L043 {ι : Type u} (a b : ι → Cardinal.{u}) (h : ∀ i, a i < b i) :
    CardinalIndexedSum a < CardinalIndexedProduct b := Cardinal.sum_lt_prod a b h
abbrev KonigsCardinalInequality := @exercise_P103L043

noncomputable abbrev prose_candidate_P103L046 (a b : Cardinal.{u}) := a^b
noncomputable abbrev CardinalExponentiation := prose_candidate_P103L046

theorem CardinalExponentiationBridge (A B : Type u) : CardinalExponentiation #A #B = #(B → A) := by
  simp only [Cardinal.mk_arrow,Cardinal.lift_id]

theorem CardinalZeroPowerBridge : (0 : Cardinal.{u})^(0 : Cardinal.{u})=1 ∧
    ∀ b : Cardinal.{u}, b ≠ 0 → (0 : Cardinal.{u})^b=0 :=
  ⟨Cardinal.power_zero 0,fun _ h => Cardinal.zero_power h⟩

theorem theorem_P103L048 {A B C D : Type u} (e : A ≃ C) (f : B ≃ D) : #(B → A)=#(D → C) :=
  Cardinal.mk_congr (Equiv.arrowCongr f e)
abbrev CardinalExponentiationIndependentOfRepresentatives := @theorem_P103L048

theorem prose_candidate_P103L049 (I : Type u) (a : Cardinal.{u}) :
    CardinalIndexedProduct (fun _ : I => a) = a ^ #I := Cardinal.prod_const' I a
abbrev CardinalExponentiationAsRepeatedProduct := prose_candidate_P103L049

theorem theorem_P104L009 (a b c : Cardinal.{u}) : a^(b+c)=a^b*a^c := Cardinal.power_add a b c
abbrev CardinalPowerAddition := theorem_P104L009
theorem theorem_P104L010 (a b c : Cardinal.{u}) : (a*b)^c=a^c*b^c := Cardinal.mul_power
abbrev CardinalPowerProduct := theorem_P104L010
theorem theorem_P104L012 (a b c : Cardinal.{u}) : a^(b*c)=(a^b)^c := Cardinal.power_mul
abbrev CardinalIteratedPower := theorem_P104L012
theorem exercise_P104L017 {a b : Cardinal.{u}} (c : Cardinal.{u}) (h : a≤b) : a^c≤b^c :=
  Cardinal.power_le_power_right h
abbrev CardinalPowerBaseMonotone := @exercise_P104L017

abbrev definition_P104L023 (a : Cardinal.{u}) := a < Cardinal.aleph0
abbrev FiniteCardinal := definition_P104L023

theorem FiniteCardinalBridge (A : Type u) : FiniteCardinal #A ↔ Finite A := Cardinal.mk_lt_aleph0_iff

theorem theorem_P104L020 (m n : ℕ) :
    (m : Cardinal.{u})+n = ((m+n : ℕ) : Cardinal.{u}) ∧
    (m : Cardinal.{u})*n = ((m*n : ℕ) : Cardinal.{u}) ∧
    (m : Cardinal.{u})^(n : Cardinal.{u}) = ((m^n : ℕ) : Cardinal.{u}) := by
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Cardinal.power_natCast,and_self]
abbrev FiniteCardinalArithmeticAgrees := theorem_P104L020

theorem theorem_P104L025 {a b : Cardinal.{u}} (ha : FiniteCardinal a) (hb : ℵ₀≤b) : a+b=b :=
  Cardinal.add_eq_right hb (le_trans ha.le hb)
abbrev FinitePlusInfiniteCardinal := @theorem_P104L025

end Halmos.NaiveSetTheory.Section24
