import Bartle.RealAnalysis.Chapter01.Countable
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi

/-! §1.3, Exercises 3–9. Positions `0,1,2` represent `a,b,c`; positions
`0,1` represent the two target labels. -/

namespace Bartle.RealAnalysis.Chapter01

open Set Function

theorem exercise_1_3_3_a : Fintype.card (Fin 2 ↪ Fin 3) = 6 := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] <;> decide

theorem hint_1_3_3_b :
    Fintype.card {f : Fin 3 → Fin 2 // Surjective f ∧ f 0 = 0} = 3 ∧
    Fintype.card {f : Fin 3 → Fin 2 // Surjective f ∧ f 0 = 1} = 3 := by
  decide

theorem exercise_1_3_3_b :
    Fintype.card {f : Fin 3 → Fin 2 // Surjective f} = 6 := by decide

theorem exercise_1_3_4 :
    ∃ e : ℕ ≃ {z : ℤ | 13 < z ∧ Odd z}, ∀ i, (e i).val = 15 + 2*(i : ℤ) := by
  let f : ℕ → {z : ℤ | 13 < z ∧ Odd z} :=
    fun i => ⟨15+2*(i : ℤ),by omega,(i : ℤ)+7,by ring⟩
  have hf : Bijective f := by
    constructor
    · intro i j h
      have : 15+2*(i : ℤ) = 15+2*(j : ℤ) := congrArg Subtype.val h
      omega
    · rintro ⟨z,hz,k,hk⟩
      exact ⟨(k-7).toNat,Subtype.ext (show 15+2*((k-7).toNat : ℤ) = z by omega)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

theorem exercise_1_3_5 :
    BijOn (fun i : ℕ => example_1_3_7_b (i-1)) (Ici 1) univ := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have h : i-1 = j-1 := p030_l24.1.1 he
    omega
  · intro z _
    obtain ⟨i,rfl⟩ := p030_l24.1.2 z
    exact ⟨i+1,show 1 ≤ i+1 by omega,rfl⟩

theorem exercise_1_3_6 :
    Ici (2 : ℕ) ⊂ Ici 1 ∧ BijOn Nat.succ (Ici 1) (Ici 2) := by
  refine ⟨ssubset_iff_exists.mpr ⟨Ici_subset_Ici.mpr (by decide),1,mem_Ici.mpr le_rfl,by simp⟩,
    fun i hi => Nat.succ_le_succ hi,Nat.succ_injective.injOn,?_⟩
  intro j hj
  change 2 ≤ j at hj
  exact ⟨j-1,show 1 ≤ j-1 by omega,by omega⟩

theorem exercise_1_3_7 (X : Type*) :
    definition_1_3_6_a X ↔ ∃ Y : Type, definition_1_3_6_a Y ∧ Nonempty (X ≃ Y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨ℕ,⟨Equiv.refl _⟩,⟨e.symm⟩⟩
  · rintro ⟨Y,h,⟨e⟩⟩
    exact (p030_l16 e).mpr h

theorem exercise_1_3_8 :
    ∃ F : Set (Set ℕ), F.Countable ∧ (∀ S ∈ F, S.Finite) ∧ (⋃₀ F).Infinite := by
  let F := range (fun i : ℕ => ({i} : Set ℕ))
  refine ⟨F,countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact finite_singleton _
  · have he : ⋃₀ F = univ := eq_univ_of_forall fun i =>
      mem_sUnion.mpr ⟨{i},⟨i,rfl⟩,rfl⟩
    rw [he]
    exact infinite_univ

theorem exercise_1_3_9 {α : Type*} {S T : Set α}
    (hs : definition_1_3_6_a S) (ht : definition_1_3_6_a T) :
    definition_1_3_6_a (S ∪ T : Set α) := by
  obtain ⟨f⟩ := hs
  obtain ⟨g⟩ := ht
  by_cases hd : Disjoint S T
  · obtain ⟨e,_⟩ := example_1_3_7_c f g hd
    exact ⟨e⟩
  · have cs : S.Countable := f.countable_iff.mp inferInstance
    have ct : T.Countable := g.countable_iff.mp inferInstance
    have hi : S.Infinite := not_finite_iff_infinite.mpr (f.infinite_iff.mp inferInstance)
    exact p030_l18 (cs.union ct)
      (not_finite_iff_infinite.mp (theorem_1_3_5_b subset_union_left hi))

abbrev TwoIntoThree := @exercise_1_3_3_a
abbrev SplitSurjections := @hint_1_3_3_b
abbrev ThreeOntoTwo := @exercise_1_3_3_b
abbrev OddTail := @exercise_1_3_4
abbrev ExplicitIntegerList := @exercise_1_3_5
abbrev ShiftProperSubset := @exercise_1_3_6
abbrev EnumerateViaAnotherSet := @exercise_1_3_7
abbrev SingletonFamily := @exercise_1_3_8
abbrev ArbitraryDenumerableUnion := @exercise_1_3_9

end Bartle.RealAnalysis.Chapter01
