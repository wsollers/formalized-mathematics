import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Order.Antichain

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem BinarySequenceNoEnumeration (f : ℕ+ → (ℕ+ → Bool)) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨n,hn⟩ := hf (fun k => !(f k k))
  have h := congrFun hn n
  cases he : f n n <;> simp [he] at h

theorem exercise_1_6_4 : ¬ Countable (ℕ+ → Bool) := by
  intro hc
  haveI := hc
  obtain ⟨e⟩ := (AbbottCountableBridge (ℕ+ → Bool)).2 ⟨hc,inferInstance⟩
  exact BinarySequenceNoEnumeration e e.surjective
abbrev BinarySequencesAreUncountable := exercise_1_6_4

abbrev definition_P047L021 := @Set.powerset
abbrev PowerSet := @definition_P047L021

theorem exercise_1_6_5_a :
    (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}} := by decide
abbrev EightSubsetsOfThreeElementSet := exercise_1_6_5_a

theorem exercise_1_6_5_b (A : Type*) [Fintype A] :
    Fintype.card (Set A) = 2 ^ Fintype.card A := Fintype.card_set
abbrev FinitePowerSetCardinality := exercise_1_6_5_b

theorem exercise_1_6_6_a :
    Function.Injective (fun x : Fin 3 => ({x} : Set (Fin 3))) ∧
    Function.Injective (fun x : Fin 3 => ({x} : Set (Fin 3))ᶜ) ∧
    (fun x : Fin 3 => ({x} : Set (Fin 3))) ≠ (fun x : Fin 3 => ({x} : Set (Fin 3))ᶜ) := by
  refine ⟨Set.singleton_injective, ?_, ?_⟩
  · intro x y h
    exact Set.singleton_injective ((by simpa using congrArg (fun s : Set (Fin 3) => sᶜ) h))
  · intro h
    have he := congrFun h 0
    have hm : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) := rfl
    rw [he] at hm
    exact hm rfl
abbrev SingletonAndComplementInjections := exercise_1_6_6_a

theorem exercise_1_6_6_b : Function.Injective (fun x : Fin 4 => ({x} : Set (Fin 4))) :=
  Set.singleton_injective
abbrev FourElementPowerSetInjection := exercise_1_6_6_b

def definition_P048L008 {A : Type*} (f : A → Set A) : Set A := {a | a ∉ f a}
abbrev CantorDiagonalSet := @definition_P048L008

theorem exercise_1_6_8_a {A : Type*} (f : A → Set A) (a : A)
    (he : f a = CantorDiagonalSet f) (ha : a ∈ CantorDiagonalSet f) : False := by
  have hn : a ∉ f a := ha
  exact hn (he.symm ▸ ha)
abbrev DiagonalSetMemberContradictsSurjectivity := @exercise_1_6_8_a

theorem exercise_1_6_8_b {A : Type*} (f : A → Set A) (a : A)
    (he : f a = CantorDiagonalSet f) (ha : a ∉ CantorDiagonalSet f) : False := by
  apply ha
  change a ∉ f a
  rwa [he]
abbrev DiagonalSetNonmemberContradictsSurjectivity := @exercise_1_6_8_b

theorem theorem_1_6_2 {A : Type*} (f : A → Set A) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a,ha⟩ := hf (CantorDiagonalSet f)
  by_cases hm : a ∈ CantorDiagonalSet f
  · exact exercise_1_6_8_a f a ha hm
  · exact exercise_1_6_8_b f a ha hm
abbrev CantorPowerSetTheorem := @theorem_1_6_2

theorem exercise_1_6_6_c :
    (∀ f : Fin 3 → Set (Fin 3), ¬ Function.Surjective f) ∧
    (∀ f : Fin 4 → Set (Fin 4), ¬ Function.Surjective f) :=
  ⟨fun f => theorem_1_6_2 f, fun f => theorem_1_6_2 f⟩
abbrev FinitePowerSetMapsCannotBeOnto := exercise_1_6_6_c

theorem exercise_1_6_7 :
    CantorDiagonalSet (fun x : Fin 3 => ({x} : Set (Fin 3))) = ∅ ∧
    CantorDiagonalSet (fun x : Fin 3 => ({x} : Set (Fin 3))ᶜ) = Set.univ ∧
    CantorDiagonalSet (fun x : Fin 4 => ({x} : Set (Fin 4))) = ∅ ∧
    (∅ : Set (Fin 3)) ∉ Set.range (fun x => ({x} : Set (Fin 3))) ∧
    (Set.univ : Set (Fin 3)) ∉ Set.range (fun x => ({x} : Set (Fin 3))ᶜ) ∧
    (∅ : Set (Fin 4)) ∉ Set.range (fun x => ({x} : Set (Fin 4))) := by
  simp [CantorDiagonalSet,definition_P048L008]
abbrev DiagonalSetsForFinitePowerSetExamples := exercise_1_6_7

theorem exercise_1_6_9 : Nonempty (Set ℕ+ ≃ ℝ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_set,Cardinal.mk_pnat,Cardinal.mk_real,Cardinal.two_power_aleph0]
abbrev PowerSetNaturalsEquinumerousWithReals := exercise_1_6_9

theorem theorem_P048L027 : ¬ Countable (Set ℕ+) := by
  obtain ⟨e⟩ := exercise_1_6_9
  intro hc
  exact theorem_1_5_6_ii (e.countable_iff.mp hc)
abbrev PowerSetNaturalsUncountable := theorem_P048L027

theorem exercise_1_6_10_a : AbbottCountable (Bool → ℕ+) :=
  (AbbottCountableBridge _).2 ⟨inferInstance,inferInstance⟩
abbrev FunctionsFromTwoPointsToNaturalsCountablyInfinite := exercise_1_6_10_a

theorem exercise_1_6_10_b : ¬ Countable (ℕ+ → Bool) := exercise_1_6_4
abbrev FunctionsFromNaturalsToTwoPointsUncountable := exercise_1_6_10_b

noncomputable def BinaryGraphIndex : ℕ+ × Bool ≃ ℕ+ := Classical.choice nonempty_equiv_of_countable

def BinaryGraphSet (s : ℕ+ → Bool) : Set ℕ+ :=
  {x | (BinaryGraphIndex.symm x).2 = s (BinaryGraphIndex.symm x).1}

theorem BinaryGraphSubsetImpliesEqual {s t : ℕ+ → Bool} (h : BinaryGraphSet s ⊆ BinaryGraphSet t) : s=t := by
  funext n
  have hm : BinaryGraphIndex (n,s n) ∈ BinaryGraphSet s := by simp [BinaryGraphSet]
  have ht := h hm
  simpa [BinaryGraphSet] using ht

theorem exercise_1_6_10_c :
    IsAntichain (· ⊆ ·) (Set.range BinaryGraphSet) ∧ ¬ (Set.range BinaryGraphSet).Countable := by
  constructor
  · rintro A ⟨s,rfl⟩ B ⟨t,rfl⟩ hne hsub
    exact hne (congrArg BinaryGraphSet (BinaryGraphSubsetImpliesEqual hsub))
  · intro hc
    have hi : Function.Injective BinaryGraphSet := fun _ _ h => BinaryGraphSubsetImpliesEqual h.subset
    have hci : Countable (Set.range BinaryGraphSet) := hc
    haveI := hci
    have hct : Countable (ℕ+ → Bool) :=
      (Equiv.ofInjective BinaryGraphSet hi).countable_iff.mpr hci
    exact exercise_1_6_4 hct
abbrev UncountableAntichainInPowerSetNaturals := exercise_1_6_10_c

end Abbott.UnderstandingAnalysis.Chapter01
