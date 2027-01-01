import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.NormNum
import Wilansky.TopologyForAnalysis.Chapter01.Decimals
import Wilansky.TopologyForAnalysis.Chapter01.SetProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Function Set Cardinal

def p025_l11 (X : Type*) : Prop := Nonempty (X ≃ ℕ+)
abbrev CountablyInfinite := p025_l11

theorem p025_l15 (X : Type*) : Countable X ↔ Finite X ∨ CountablyInfinite X := by
  constructor
  · intro countable
    rcases finite_or_infinite X with finite | infinite
    · exact Or.inl finite
    · exact Or.inr (inferInstance : Nonempty (X ≃ ℕ+))
  · rintro (finite | countablyInfinite)
    · infer_instance
    · change Nonempty (X ≃ ℕ+) at countablyInfinite
      obtain ⟨enumeration⟩ := countablyInfinite
      exact enumeration.injective.countable
abbrev CountableDichotomy := p025_l15

theorem p025_l16 (X : Type*) : Uncountable X ↔ ¬Countable X :=
  uncountable_iff_not_countable X
abbrev UncountableCriterion := p025_l16

theorem p025_l17 : ∃ members : Set ℝ, ¬members.Countable := ⟨univ, not_countable_real⟩
abbrev UncountableSetExists := p025_l17

theorem problem_1_2_101 : Nonempty (ℝ ≃ EuclideanSpace ℝ (Fin 2)) := by
  have axis : Injective (fun x : ℝ => (x, (0 : ℝ))) :=
    fun _ _ equal => congrArg Prod.fst equal
  obtain ⟨pair, bijective⟩ :=
    Function.Embedding.schroeder_bernstein axis problem_1_2_101_hint_injective
  exact ⟨(Equiv.ofBijective pair bijective).trans problem_1_1_7.symm⟩
abbrev RealLineEquinumerousWithPlane := problem_1_2_101

theorem problem_1_2_102 {X : Type*} {label : X → ℕ+} (distinct : Injective label) :
    Countable X := distinct.countable
abbrev CountableByPositiveLabels := @problem_1_2_102

theorem problem_1_2_103 {X : Type*} {list : ℕ+ → X} (exhaustive : Surjective list) :
    Countable X := exhaustive.countable
abbrev CountableByEnumeration := @problem_1_2_103

theorem problem_1_2_104 : ∃ blocks : ℕ+ → Set ℕ+, (⋃ i, blocks i) = Set.univ ∧
    (∀ i, (blocks i).Infinite) ∧ Pairwise (fun i j => Disjoint (blocks i) (blocks j)) := by
  let pair : ℕ+ × ℕ+ ≃ ℕ+ := Classical.choice inferInstance
  refine ⟨fun i => range (fun j => pair (i, j)), ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro n
    exact mem_iUnion.mpr ⟨(pair.symm n).1, (pair.symm n).2, pair.apply_symm_apply n⟩
  · intro i
    exact infinite_range_of_injective fun _ _ equal => congrArg Prod.snd (pair.injective equal)
  · intro i j distinct
    apply disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, equal⟩
    exact distinct (congrArg Prod.fst (pair.injective equal.symm))
abbrev InfinitePartitionOfPositiveIntegers := problem_1_2_104

abbrev p026_l43 := ℕ+ → Bool
abbrev BinarySequences := p026_l43

theorem problem_1_2_201_diagonal (rows : ℕ+ → BinarySequences) :
    (fun n => !(rows n n)) ∉ range rows := by
  rintro ⟨index, equal⟩
  have impossible : rows index index = !(rows index index) := congrFun equal index
  cases bit : rows index index <;> simp [bit] at impossible
abbrev ComplementaryDiagonalMissing := problem_1_2_201_diagonal

theorem problem_1_2_201_sequences : Uncountable BinarySequences := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro rows exhaustive
  let positiveRows := rows ∘ Equiv.pnatEquivNat
  exact problem_1_2_201_diagonal positiveRows
    ((exhaustive.comp Equiv.pnatEquivNat.surjective) _)
abbrev BinarySequencesUncountable := problem_1_2_201_sequences

theorem problem_1_2_201_reals : Uncountable ℝ := by
  letI := problem_1_2_201_sequences
  have reindex : Injective (fun bits : BinarySequences => bits ∘ Equiv.pnatEquivNat.symm) := by
    intro first second equal
    funext n
    simpa using congrFun equal (Equiv.pnatEquivNat n)
  have embedding := cantorFunction_injective (c := 1 / 3) (by norm_num) (by norm_num)
  exact (embedding.comp reindex).uncountable
abbrev BinarySequencesForceUncountableReals := problem_1_2_201_reals

abbrev p026_l47 (X : Type*) := Set X
abbrev PowerSet := p026_l47

theorem problem_1_2_202 : Uncountable (Set ℕ+) := by
  letI := problem_1_2_201_sequences
  have encoding : Injective (fun bits : BinarySequences => {i | bits i = true}) := by
    intro first second equal
    funext i
    have same : first i = true ↔ second i = true := Set.ext_iff.mp equal i
    cases left : first i <;> cases right : second i <;> simp_all
  exact encoding.uncountable
abbrev PowerSetOfPositiveIntegersUncountable := problem_1_2_202

def p027_l07 (small large : Type*) : Prop :=
  (∃ map : small → large, Injective map) ∧ ¬∃ map : large → small, Injective map
abbrev StrictlyLargerCardinality := p027_l07

theorem problem_1_2_203 (X : Type*) : p027_l07 X (Set X) :=
  ⟨⟨fun x => {x}, singleton_injective⟩,
    fun ⟨compression, injective⟩ => Function.cantor_injective compression injective⟩
abbrev PowerSetStrictlyLarger := problem_1_2_203

theorem problem_1_2_204_counterexample :
    Nonempty ((Unit × Unit) ≃ Unit) ∧ ¬(Infinite Unit ∨ IsEmpty Unit) := by
  refine ⟨⟨subsingletonProdSelfEquiv⟩, ?_⟩
  rintro (infinite | empty)
  · exact infinite.not_finite inferInstance
  · exact empty.false ()
abbrev SingletonSquareException := problem_1_2_204_counterexample

-- One-point sets included because of Errata Wilansky-003.
theorem problem_1_2_204_corrected (X : Type*) :
    Nonempty ((X × X) ≃ X) ↔ Infinite X ∨ Subsingleton X := by
  constructor
  · rintro ⟨pairing⟩
    rcases finite_or_infinite X with finite | infinite
    · right
      apply Finite.card_le_one_iff_subsingleton.mp
      have equation := Nat.card_congr pairing
      rw [Nat.card_prod] at equation
      by_contra! larger
      nlinarith
    · exact Or.inl infinite
  · rintro (infinite | small)
    · apply Cardinal.eq.mp
      rw [← Cardinal.mul_def, Cardinal.mul_eq_self (aleph0_le_mk X)]
    · exact ⟨subsingletonProdSelfEquiv⟩
abbrev SquareBijectionCriterion := problem_1_2_204_corrected

theorem problem_1_2_205_size : #(Equiv.Perm ℕ+) = 2 ^ #ℕ+ := mk_perm_eq_two_power
abbrev CardinalityOfPositivePermutations := problem_1_2_205_size

theorem problem_1_2_205_uncountable : Uncountable (Equiv.Perm ℕ+) := by
  rw [← aleph0_lt_mk_iff, problem_1_2_205_size, mk_pnat]
  exact Cardinal.cantor ℵ₀
abbrev PositivePermutationsUncountable := problem_1_2_205_uncountable

end Wilansky.TopologyForAnalysis.Chapter01
