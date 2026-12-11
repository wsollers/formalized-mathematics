import Kaplansky.SetTheoryAndMetricSpaces.Section2_1.InfiniteSets
import Mathlib.SetTheory.ZFC.Basic

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_2
universe u
variable {α β : Type u}
open Cardinal Set
open scoped Cardinal

abbrev cardinal := Cardinal
abbrev CardinalNumber := cardinal
abbrev cardinalOf := @Cardinal.mk
abbrev CardinalOfSet := @cardinalOf
abbrev alephZero : Cardinal := ℵ₀
abbrev AlephZero := alephZero
abbrev continuum : Cardinal := 𝔠
abbrev Continuum := continuum
abbrev pleasant (mem : α → α → Prop) (a : α) := ¬ mem a a
abbrev PleasantObject := @pleasant
abbrev homological (describes : α → α → Prop) (a : α) := describes a a
abbrev HomologicalObject := @homological
abbrev heterological (describes : α → α → Prop) (a : α) := ¬ describes a a
abbrev HeterologicalObject := @heterological

theorem theorem_6 (f : α → Set α) : ¬ Function.Surjective f := Function.cantor_surjective f
abbrev NoSurjectionOntoPowerSet := @theorem_6

theorem cardinalEqualityIffEquivalence : #α = #β ↔ Nonempty (α ≃ β) := Cardinal.eq
abbrev CardinalEqualityIffEquivalence := @cardinalEqualityIffEquivalence

theorem equinumerosityEquivalence : Equivalence (fun A B : Type u => Nonempty (A ≃ B)) := by
  refine ⟨fun A => ⟨Equiv.refl A⟩, ?_, ?_⟩
  · rintro A B ⟨e⟩
    exact ⟨e.symm⟩
  · rintro A B C ⟨e⟩ ⟨f⟩
    exact ⟨e.trans f⟩
abbrev EquinumerosityIsEquivalence := equinumerosityEquivalence

theorem cardinalAlephZeroIff : #α = ℵ₀ ↔ Countable α ∧ Infinite α := by
  rw [le_antisymm_iff, Cardinal.mk_le_aleph0_iff, Cardinal.aleph0_le_mk_iff]
abbrev CardinalAlephZeroIffCountablyInfinite := @cardinalAlephZeroIff

theorem realCardinalContinuum : #ℝ = 𝔠 ∧ 𝔠 ≠ ℵ₀ :=
  ⟨Cardinal.mk_real, Cardinal.aleph0_lt_continuum.ne.symm⟩
abbrev RealCardinalIsContinuum := realCardinalContinuum

theorem noPowersetEquivalence : ¬ Nonempty (α ≃ Set α) := by
  rintro ⟨e⟩
  exact theorem_6 e e.surjective
abbrev NoPowersetEquivalence := @noPowersetEquivalence

theorem finiteCantorInequality (n : ℕ) : n < 2 ^ n := n.lt_two_pow_self
abbrev FiniteCantorInequality := finiteCantorInequality

theorem diagonalMissing (f : α → Set α) : {a | a ∉ f a} ∉ Set.range f := by
  rintro ⟨a, ha⟩
  have h : a ∈ f a ↔ a ∉ f a := Iff.of_eq (congrArg (fun S : Set α => a ∈ S) ha)
  exact iff_not_self h
abbrev DiagonalSetMissingFromRange := @diagonalMissing

theorem positiveDiagonalNeedNotBeMissing :
    ∃ f : Unit → Set Unit, {a | a ∈ f a} ∈ Set.range f := by
  exact ⟨fun _ => Set.univ, (), rfl⟩
abbrev PositiveDiagonalNeedNotBeMissing := positiveDiagonalNeedNotBeMissing

theorem threeElementDiagonalExample :
    let f : Fin 3 → Set (Fin 3) := fun i =>
      if i = 0 then {1} else if i = 1 then {1,2} else {0,1}
    {i | i ∉ f i} = {0,2} ∧ {0,2} ∉ Set.range f := by
  dsimp
  constructor
  · ext i
    fin_cases i <;> norm_num <;> decide
  · rintro ⟨i, hi⟩
    have hh := congrArg (fun S : Set (Fin 3) => (1 : Fin 3) ∈ S) hi
    fin_cases i <;> norm_num [Fin.ext_iff] at hh
abbrev ThreeElementDiagonalExample := threeElementDiagonalExample

theorem russellParadox (mem : α → α → Prop) :
    ¬ ∃ R : α, ∀ A, mem A R ↔ ¬ mem A A := by
  rintro ⟨R, hR⟩
  exact iff_not_self (hR R)
abbrev RussellParadox := @russellParadox

theorem heterologicalParadox (describes : α → α → Prop) :
    ¬ ∃ h : α, ∀ a, describes h a ↔ ¬ describes a a := by
  rintro ⟨h, hh⟩
  exact iff_not_self (hh h)
abbrev HeterologicalParadox := @heterologicalParadox

theorem twoCardParadox (p q : Prop) : ¬ ((p ↔ q) ∧ (q ↔ ¬ p)) := by
  rintro ⟨h, k⟩
  exact iff_not_self (h.trans k)
abbrev TwoCardParadox := twoCardParadox

theorem liarParadox (p : Prop) : ¬ (p ↔ ¬ p) := iff_not_self
abbrev LiarParadox := liarParadox

theorem russellClassNotASet : ¬ ∃ R : ZFSet, ∀ A : ZFSet, A ∈ R ↔ A ∉ A :=
  russellParadox (· ∈ ·)
abbrev RussellClassNotASet := russellClassNotASet

theorem exercise_1 : #(Set.Ioi (0 : ℝ)) = 𝔠 := Cardinal.mk_Ioi_real 0
abbrev PositiveRealsHaveContinuumCardinality := exercise_1

theorem exercise_2 : #(Set.Ioo (0 : ℝ) 1) = 𝔠 := Cardinal.mk_Ioo_real (by norm_num)
abbrev OpenUnitIntervalHasContinuumCardinality := exercise_2

theorem exercise_3 : #(Set.Icc (0 : ℝ) 1) = 𝔠 ∧ #(Set.Ico (0 : ℝ) 1) = 𝔠 :=
  ⟨Cardinal.mk_Icc_real (by norm_num), Cardinal.mk_Ico_real (by norm_num)⟩
abbrev ClosedAndHalfOpenUnitIntervalsHaveContinuumCardinality := exercise_3

theorem exercise_4 (a b : ℝ) (hab : a < b) :
    #(Set.Ioo a b) = 𝔠 ∧ #(Set.Icc a b) = 𝔠 ∧ #(Set.Ico a b) = 𝔠 ∧ #(Set.Ioc a b) = 𝔠 :=
  ⟨Cardinal.mk_Ioo_real hab, Cardinal.mk_Icc_real hab,
    Cardinal.mk_Ico_real hab, Cardinal.mk_Ioc_real hab⟩
abbrev NondegenerateRealIntervalsHaveContinuumCardinality := exercise_4

theorem exercise_5 : #{x : ℝ // Irrational x} = 𝔠 ∧
    #{x : ℝ // Transcendental ℚ x} = 𝔠 := by
  have hcard (S : Set ℝ) (hS : S.Countable) : #(Sᶜ : Set ℝ) = 𝔠 := by
    rw [Cardinal.mk_compl_of_infinite S
      (hS.le_aleph0.trans_lt (Cardinal.aleph0_lt_mk_iff.mpr inferInstance)), Cardinal.mk_real]
  constructor
  · have he : {x : ℝ | Irrational x} = (Set.range (fun q : ℚ => (q : ℝ)))ᶜ := by
      ext x
      simp [Irrational]
    change #({x : ℝ | Irrational x} : Set ℝ) = 𝔠
    rw [he]
    exact hcard _ (Set.countable_range _)
  · exact hcard {x : ℝ | IsAlgebraic ℚ x} Section2_1.theorem_4
abbrev IrrationalsAndTranscendentalsHaveContinuumCardinality := exercise_5
end Kaplansky.SetTheoryAndMetricSpaces.Section2_2

