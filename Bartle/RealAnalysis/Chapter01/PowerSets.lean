import Bartle.RealAnalysis.Chapter01.Unions
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset

/-! §1.3, Exercises 10–12. -/

namespace Bartle.RealAnalysis.Chapter01

open Set
variable {α : Type*}

theorem hint_1_3_11 {a : α} {S : Set α} (ha : a ∉ S) :
    𝒫 (insert a S) = 𝒫 S ∪ insert a '' 𝒫 S ∧
    Disjoint (𝒫 S) (insert a '' 𝒫 S) ∧
    (insert a '' 𝒫 S).ncard = (𝒫 S).ncard :=
  ⟨powerset_insert _ _, disjoint_powerset_insert ha, (powerset_insert_injOn ha).ncard_image⟩

theorem exercise_1_3_11 (S : Set α) (hs : S.Finite) : (𝒫 S).ncard = 2^S.ncard := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a S ha hs ih =>
    obtain ⟨he,hd,hc⟩ := hint_1_3_11 ha
    rw [he,ncard_union_eq hd hs.powerset (hs.powerset.image _),hc,ih,
      ncard_insert_of_notMem ha hs,pow_succ,mul_two]

theorem p033_l64 (S : Set α) : ∅ ∈ 𝒫 S ∧ S ∈ 𝒫 S := ⟨empty_subset _,Subset.rfl⟩

theorem hint_1_3_10_a :
    𝒫 ({1,2} : Set ℕ) = {∅,{1},{2},{1,2}} := by
  have h : 𝒫 ({2} : Set ℕ) = {∅,{2}} := by
    simpa only [powerset_empty,image_singleton,insert_empty_eq,singleton_union] using
      powerset_insert (∅ : Set ℕ) 2
  rw [powerset_insert,h]
  simp only [image_insert_eq,image_singleton,insert_empty_eq]
  ext X
  simp only [mem_union,mem_singleton_iff,mem_insert_iff]
  tauto

theorem exercise_1_3_10_a : (𝒫 ({1,2} : Set ℕ)).ncard = 4 := by
  rw [exercise_1_3_11 _ (by simp)]
  rw [ncard_insert_of_notMem (by norm_num),ncard_singleton] <;> norm_num

theorem exercise_1_3_10_b : (𝒫 ({1,2,3} : Set ℕ)).ncard = 8 := by
  rw [exercise_1_3_11 _ (by simp)]
  rw [ncard_insert_of_notMem (by norm_num),ncard_insert_of_notMem (by norm_num),ncard_singleton] <;>
    norm_num

theorem exercise_1_3_10_c : (𝒫 ({1,2,3,4} : Set ℕ)).ncard = 16 := by
  rw [exercise_1_3_11 _ (by simp)]
  rw [ncard_insert_of_notMem (by norm_num),ncard_insert_of_notMem (by norm_num),
    ncard_insert_of_notMem (by norm_num),ncard_singleton] <;> norm_num

theorem hint_1_3_12 :
    (∀ m : ℕ, (𝒫 (Iic m)).Finite) ∧
    {S : Set ℕ | S.Finite} = ⋃ m : ℕ, 𝒫 (Iic m) := by
  refine ⟨fun m => (finite_le_nat m).powerset,?_⟩
  ext S
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (show S.Finite from h).bddAbove
    exact mem_iUnion.mpr ⟨m,fun _ hx => hm hx⟩
  · intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    exact (finite_le_nat m).subset hm

theorem exercise_1_3_12 : {S : Set ℕ | S.Finite}.Countable := by
  rw [hint_1_3_12.2]
  exact theorem_1_3_12 _ fun m => (hint_1_3_12.1 m).countable

abbrev PowerSetSplit := @hint_1_3_11
abbrev PowerSetInduction := @exercise_1_3_11
abbrev FullPowerSet := @p033_l64
abbrev TwoLabelSubsets := @hint_1_3_10_a
abbrev TwoLabelCount := @exercise_1_3_10_a
abbrev ThreeLabelCount := @exercise_1_3_10_b
abbrev FourLabelCount := @exercise_1_3_10_c
abbrev FiniteSubsetStrata := @hint_1_3_12
abbrev CountableFiniteSubsets := @exercise_1_3_12

end Bartle.RealAnalysis.Chapter01
