import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Order.OrderIsoNat
import Abbott.UnderstandingAnalysis.Chapter01.DiagonalPairing

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_5_1 {α : Type*} (A : Set α) (e : ℕ+ ≃ α) (hA : A.Infinite) :
    ∃ g : ℕ+ ≃ A, StrictMono (fun n => e.symm (g n).val) := by
  let f : ℕ ≃ α := Equiv.pnatEquivNat.symm.trans e
  let T : Set ℕ := f ⁻¹' A
  let t : T ≃ A := {
    toFun := fun n => ⟨f n.val, n.property⟩
    invFun := fun a => ⟨f.symm a.val, by simp [T, a.property]⟩
    left_inv := fun n => Subtype.ext (f.symm_apply_apply n.val)
    right_inv := fun a => Subtype.ext (f.apply_symm_apply a.val) }
  haveI : Infinite A := hA.to_subtype
  haveI : Infinite T := Infinite.of_injective t.symm t.symm.injective
  let o := Nat.Subtype.orderIsoOfNat T
  refine ⟨Equiv.pnatEquivNat.trans (o.toEquiv.trans t), ?_⟩
  intro i j hij
  have hh := o.strictMono (show i.natPred < j.natPred by
    have hi := i.pos; have hj := j.pos
    change (i : ℕ) - 1 < (j : ℕ) - 1
    change (i : ℕ) < (j : ℕ) at hij
    omega)
  change e.symm (e (Equiv.pnatEquivNat.symm (o i.natPred).val)) <
    e.symm (e (Equiv.pnatEquivNat.symm (o j.natPred).val))
  simp only [Equiv.symm_apply_apply]
  change (o i.natPred).val + 1 < (o j.natPred).val + 1
  exact Nat.add_lt_add_right hh 1
abbrev IncreasingEnumerationOfInfiniteSubset := @exercise_1_5_1

theorem exercise_1_5_3_a {α : Type*} (A B : Set α)
    (hA : AbbottCountable A) (hB : AbbottCountable B) :
    A ∪ (B \ A) = A ∪ B ∧ Disjoint A (B \ A) ∧ AbbottCountable ↥(A ∪ B) := by
  refine ⟨by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto,
    Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha), ?_⟩
  apply (AbbottCountableBridge _).2
  have ha := (AbbottCountableBridge A).1 hA
  have hb := (AbbottCountableBridge B).1 hB
  exact ⟨Set.Countable.union ha.1 hb.1,
    ((Set.infinite_coe_iff.mp ha.2).mono Set.subset_union_left).to_subtype⟩
abbrev TwoCountableSetsUnionByDisjointParts := @exercise_1_5_3_a

/-- Finite-stage induction cannot by itself establish a union-stage property. -/
theorem exercise_1_5_3_b :
    (∀ n : ℕ, (Set.Iic n).Finite) ∧ ¬ (⋃ n : ℕ, Set.Iic n).Finite := by
  refine ⟨fun n => Set.finite_Iic n, ?_⟩
  have he : (⋃ n : ℕ, Set.Iic n) = Set.univ := by ext x; simp
  rw [he]
  exact Set.infinite_univ
abbrev FiniteStagesDoNotIncludeInfiniteUnionStage := exercise_1_5_3_b

theorem exercise_1_5_3_c {α : Type*} (A : ℕ+ → Set α)
    (hA : ∀ n, AbbottCountable (A n)) :
    Nonempty (ℕ+ × ℕ+ ≃ ℕ+) ∧ AbbottCountable (⋃ n, A n) :=
  ⟨⟨PositiveDiagonalPairEquivalence⟩, theorem_1_5_8_ii A hA⟩
abbrev PairEnumerationProvesCountableUnion := @exercise_1_5_3_c

theorem exercise_1_5_4_a (a b : ℝ) (hab : a < b) :
    Nonempty (Set.Ioo a b ≃ ℝ) := theorem_P039L092 a b hab
abbrev BoundedOpenIntervalCardinality := exercise_1_5_4_a

theorem exercise_1_5_4_b (a : ℝ) : Nonempty (Set.Ioi a ≃ ℝ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_Ioi_real, Cardinal.mk_real]
abbrev OpenRayCardinality := exercise_1_5_4_b

theorem exercise_1_5_5_a (A : Type*) : Nonempty (A ≃ A) := ⟨Equiv.refl A⟩
abbrev EquinumerosityReflexive := exercise_1_5_5_a

theorem exercise_1_5_5_b (A B : Type*) : Nonempty (A ≃ B) ↔ Nonempty (B ≃ A) :=
  ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
abbrev EquinumerositySymmetric := exercise_1_5_5_b

theorem exercise_1_5_5_c (A B C : Type*) (hAB : Nonempty (A ≃ B))
    (hBC : Nonempty (B ≃ C)) : Nonempty (A ≃ C) := by
  obtain ⟨e⟩ := hAB
  obtain ⟨f⟩ := hBC
  exact ⟨e.trans f⟩
abbrev EquinumerosityTransitive := exercise_1_5_5_c

end Abbott.UnderstandingAnalysis.Chapter01
