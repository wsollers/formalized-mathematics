import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Denumerable
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-! # §2.3 · Equipotence and algebraic numbers (PDF 62–63, Note 15) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Set Polynomial

abbrev p062_l33 {α β : Type*} (A : Set α) (B : Set β) : Prop := Nonempty (A ≃ B)

abbrev CardinalEquivalence := @p062_l33

theorem p062_l34 {α β : Type*} (A : Set α) (B : Set β) :
    p062_l33 A B ↔ ∃ f : A → B, Function.Bijective f := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e, e.bijective⟩
  · rintro ⟨f, hf⟩
    exact ⟨Equiv.ofBijective f hf⟩

abbrev EquipotentIffBijective := @p062_l34

theorem exercise_2_3_7_a (A : Set ℝ) : p062_l33 A A := by
  exact ⟨Equiv.refl A⟩

abbrev EquipotenceReflexive := exercise_2_3_7_a

theorem exercise_2_3_7_b (A B : Set ℝ) (h : p062_l33 A B) : p062_l33 B A := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

abbrev EquipotenceSymmetric := exercise_2_3_7_b

theorem exercise_2_3_7_c (A B C : Set ℝ) (h : p062_l33 A B) (g : p062_l33 B C) :
    p062_l33 A C := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := g
  exact ⟨e.trans d⟩

abbrev EquipotenceTransitive := exercise_2_3_7_c

theorem exercise_2_3_7 : Equivalence (p062_l33 (α := ℝ) (β := ℝ)) := by
  exact ⟨exercise_2_3_7_a, fun {_ _} h => exercise_2_3_7_b _ _ h,
    fun {_ _ _} h g => exercise_2_3_7_c _ _ _ h g⟩

abbrev EquipotenceIsEquivalence := exercise_2_3_7

theorem exercise_2_3_8 {α β : Type*} (A : Set α) (B : Set β) (hA : A.Finite) (hB : B.Finite) :
    p062_l33 A B ↔ A.ncard = B.ncard := by
  letI : Finite A := hA.to_subtype
  letI : Finite B := hB.to_subtype
  exact (Finite.card_eq (α := A) (β := B)).symm

abbrev FiniteEquipotenceCriterion := @exercise_2_3_8

theorem exercise_2_3_9 (S : Set ℝ) (hS : S.Infinite) (hc : S.Countable) :
    Nonempty (S ≃ ℕ) := by
  letI : Infinite S := infinite_coe_iff.mpr hS
  letI : Countable S := hc.to_subtype
  exact nonempty_equiv_of_countable

abbrev InfiniteCountableEnumerationWithoutRepeats := exercise_2_3_9

theorem exercise_2_3_9_example :
    ∃ S : Set ℝ, S.Infinite ∧ ¬ Nonempty (S ≃ ℕ) := by
  refine ⟨univ, infinite_univ, ?_⟩
  rintro ⟨e⟩
  exact Cardinal.not_countable_real (countable_coe_iff.mp (e.countable_iff.mpr inferInstance))

abbrev RealLineIsNotDenumerable := exercise_2_3_9_example

abbrev p063_l13 (x : ℝ) := IsAlgebraic ℤ x

abbrev AlgebraicReal := p063_l13

abbrev p063_l19 (x : ℝ) := Transcendental ℤ x

abbrev TranscendentalReal := p063_l19

-- The zero polynomial cannot be admitted as an equation witnessing algebraicity.
theorem p063_l13_zero :
    ¬ {x : ℝ | ∃ p : ℤ[X], aeval x p = 0}.Countable := by
  intro h
  apply Cardinal.not_countable_real
  apply h.mono
  intro x _
  exact ⟨0, map_zero (aeval x : ℤ[X] →ₐ[ℤ] ℝ)⟩

abbrev ZeroPolynomialDefeatsCountability := p063_l13_zero

theorem p063_l15 : AlgebraicReal (Real.sqrt 2) := by
  refine ⟨X ^ 2 - C (2 : ℤ), (monic_X_pow_sub_C (2 : ℤ) (by decide : 2 ≠ (0 : ℕ))).ne_zero,
    ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, Real.sq_sqrt (by norm_num)]
  norm_num

abbrev AlgebraicRootTwo := p063_l15

-- Rank the equations instead of choosing a preferred equation for each root.
theorem note_2_3_10 :
    ∃ p : ℕ → ℤ[X], (∀ n, ((p n).rootSet ℝ).Finite) ∧
      {x : ℝ | AlgebraicReal x} = ⋃ n, (p n).rootSet ℝ := by
  letI : Countable ℤ[X] := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Polynomial.cardinalMk_eq_max]
    exact max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl
  obtain ⟨p, hp⟩ := exists_surjective_nat ℤ[X]
  refine ⟨p, fun n => (p n).rootSet_finite ℝ, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨n, rfl⟩ := hp q
    exact mem_iUnion.mpr ⟨n, mem_rootSet.mpr ⟨hq, he⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact ⟨p n, mem_rootSet.mp hn⟩

abbrev FiniteAlgebraicRootLists := note_2_3_10

theorem exercise_2_3_10 : {x : ℝ | AlgebraicReal x}.Countable := by
  exact Algebraic.countable ℤ ℝ

abbrev CountableAlgebraicReals := exercise_2_3_10

theorem exercise_2_3_10_others :
    ¬ {x : ℝ | TranscendentalReal x ∧ x ≠ Real.exp 1 ∧ x ≠ Real.pi}.Countable := by
  intro h
  have hf : ({Real.exp 1, Real.pi} : Set ℝ).Countable :=
    (countable_singleton Real.pi).insert (Real.exp 1)
  apply Cardinal.not_countable_real
  apply (exercise_2_3_10.union (hf.union h)).mono
  intro x _
  by_cases ha : AlgebraicReal x
  · exact Or.inl ha
  by_cases he : x = Real.exp 1
  · exact Or.inr (Or.inl (Or.inl he))
  by_cases hp : x = Real.pi
  · exact Or.inr (Or.inl (Or.inr hp))
  exact Or.inr (Or.inr ⟨ha, he, hp⟩)

abbrev UncountablyManyOtherTranscendentals := exercise_2_3_10_others

end Bruckner.ElementaryRealAnalysis.Chapter02
