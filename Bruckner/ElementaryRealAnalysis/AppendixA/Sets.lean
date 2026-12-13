import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.Lattice
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Appendix A.2.1: sets, ordered pairs and relations; Exercises A.2.12–13. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Set

variable {α β ι : Type*}

abbrev p965_l20 (α : Type*) := Set α
abbrev Collection := p965_l20

theorem p966_l6 (x : α) (A : Set α) : x ∉ A ↔ ¬ x ∈ A := by
  rfl
abbrev Nonmembership := @p966_l6

theorem p966_l10 (x : α) : x ∉ (∅ : Set α) := by
  exact Set.notMem_empty x
abbrev EmptySetHasNoElements := @p966_l10

abbrev p966_l11 := ℕ+
abbrev AppendixCountingNumbers := p966_l11

abbrev p966_l12 := ℤ
abbrev Integers := p966_l12

theorem p966_l13 (x : ℚ) : ∃ m n : ℤ, n ≠ 0 ∧ x = (m : ℚ) / n := by
  refine ⟨x.num, x.den, by exact_mod_cast x.den_nz, ?_⟩
  simpa using (Rat.num_div_den x).symm
abbrev RationalAsIntegerQuotient := p966_l13

abbrev p966_l15 := ℝ
abbrev RealNumbers := p966_l15

theorem p966_l16 (a b x : ℝ) (_hab : a < b) : x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b := by
  exact Set.mem_Icc
abbrev ClosedIntervalMembership := p966_l16

theorem p966_l18 (a : ℝ) : Icc a a = {a} := by
  exact Set.Icc_self a
abbrev DegenerateClosedInterval := p966_l18

theorem p966_l20 (a b x : ℝ) (_hab : a < b) : x ∈ Ioo a b ↔ a < x ∧ x < b := by
  exact Set.mem_Ioo
abbrev OpenIntervalMembership := p966_l20

theorem p966_l22 (a x : ℝ) :
    (x ∈ Ioi a ↔ a < x) ∧ (x ∈ Iio a ↔ x < a) ∧
    (x ∈ Ici a ↔ a ≤ x) ∧ (x ∈ Iic a ↔ x ≤ a) ∧ x ∈ @Set.univ ℝ := by
  exact ⟨Set.mem_Ioi, Set.mem_Iio, Set.mem_Ici, Set.mem_Iic, Set.mem_univ x⟩
abbrev UnboundedIntervalMembership := p966_l22

theorem p967_l4 (x : ℝ) :
    (x ∈ ({1, -3, Real.sqrt 7, 9} : Set ℝ) ↔
      x = 1 ∨ x = -3 ∨ x = Real.sqrt 7 ∨ x = 9) ∧
    ([1, -3, Real.sqrt 7, 9] : List ℝ).Nodup := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have h₁ : (1 : ℝ) ≠ Real.sqrt 7 := by intro he; rw [← he] at h; norm_num at h
  have h₂ : (-3 : ℝ) ≠ Real.sqrt 7 := by intro he; rw [← he] at h; norm_num at h
  have h₃ : Real.sqrt 7 ≠ 9 := by intro he; rw [he] at h; norm_num at h
  norm_num [h₁, h₂, h₃]
abbrev FourListedReals := p967_l4

theorem p967_l10 (l m : List α) (h : l.Perm m) : {x | x ∈ l} = {x | x ∈ m} := by
  exact Set.ext fun _ => h.mem_iff
abbrev ListedSetIgnoresOrder := @p967_l10

theorem p967_l16 (P : α → Prop) (A : Set α) (x : α) :
    (x ∈ {y | P y} ↔ P x) ∧ (x ∈ {y ∈ A | P y} ↔ x ∈ A ∧ P x) := by
  exact ⟨Set.mem_setOf, Set.mem_sep_iff⟩
abbrev SetBuilderMembership := @p967_l16

theorem p967_l21 (x : ℝ) :
    x ∈ Set.range (fun n : ℕ+ => 1 / (n.val : ℝ)) ↔
      ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) = x := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, n.2, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩
abbrev ReciprocalsOfCountingNumbers := p967_l21

theorem p967_l27 (A B : Set α) : A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B := by
  exact Iff.of_eq Set.subset_def
abbrev InclusionAllowsEquality := @p967_l27

theorem p967_l28 (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  exact Set.mem_inter_iff x A B
abbrev IntersectionMembership := @p967_l28

theorem p967_l29 (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  exact Set.mem_union x A B
abbrev UnionMembership := @p967_l29

theorem p967_l30 (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  exact Set.mem_sdiff x
abbrev RelativeDifferenceMembership := @p967_l30

theorem p968_l7 (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  exact Set.sdiff_inter_sdiff.symm
abbrev DifferenceOfUnion := @p968_l7

theorem p968_l9 (A B C : Set α) : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  exact Set.sdiff_inter
abbrev DifferenceOfIntersection := @p968_l9

-- With no indices, the intersection on the right is the entire ambient type.
theorem p968_l14_counterexample :
    ((∅ : Set Unit) \ ⋃ _ : Empty, (∅ : Set Unit)) ≠
      ⋂ _ : Empty, ((∅ : Set Unit) \ ∅) := by
  intro h
  have hx : () ∈ ⋂ _ : Empty, ((∅ : Set Unit) \ ∅) :=
    Set.mem_iInter.mpr fun i => nomatch i
  rw [← h] at hx
  exact Set.notMem_empty () hx.1
abbrev EmptyIndexDifferenceCounterexample := p968_l14_counterexample

theorem p968_l14_corrected [Nonempty ι] (A : Set α) (B : ι → Set α) :
    (A \ ⋃ i, B i) = ⋂ i, A \ B i := by
  exact Set.sdiff_iUnion A B
abbrev DifferenceOfNonemptyIndexedUnion := @p968_l14_corrected

theorem p968_l24 (A : Set α) (B : ι → Set α) :
    (A \ ⋂ i, B i) = ⋃ i, A \ B i := by
  exact Set.sdiff_iInter A B
abbrev DifferenceOfIndexedIntersection := @p968_l24

theorem p968_l33 (B : ι → Set α) (x : α) :
    ((x ∈ ⋃ i, B i) ↔ ∃ i, x ∈ B i) ∧ ((x ∈ ⋂ i, B i) ↔ ∀ i, x ∈ B i) := by
  exact ⟨Set.mem_iUnion, Set.mem_iInter⟩
abbrev IndexedSetMembership := @p968_l33

theorem p968_l42 (x : ℕ) : 1806 + x = x ^ 2 ↔ x = 43 := by
  constructor
  · intro h
    have he : 1806 + (x : ℤ) = (x : ℤ) ^ 2 := by exact_mod_cast h
    have hz : ((x : ℤ) - 43) * (x + 42 : ℤ) = 0 := by nlinarith
    have hpos : (0 : ℤ) < (x : ℤ) + 42 := by omega
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')
    exact_mod_cast hx
  · rintro rfl
    norm_num
abbrev DeMorganSquareYearAge := p968_l42

theorem p968_l44 (A : Set α) (B : Set β) (a : α) (b : β) :
    (a, b) ∈ A ×ˢ B ↔ a ∈ A ∧ b ∈ B := by
  exact Set.mem_prod
abbrev CartesianProductMembership := @p968_l44

theorem p968_l46 (x y : α) : (x, y) = (y, x) ↔ x = y := by
  exact ⟨fun h => congrArg Prod.fst h, by rintro rfl; rfl⟩
abbrev OrderedPairSwapCriterion := @p968_l46

theorem p969_l8 (A B : Set α) (a b : ℝ) :
    ((A, B) ∈ {p : Prod (Set α) (Set α) | p.1 ⊆ p.2} ↔ A ⊆ B) ∧
    ((a, b) ∈ {p : ℝ × ℝ | p.1 < p.2} ↔ a < b) := by
  exact ⟨Iff.rfl, Iff.rfl⟩
abbrev InclusionAndOrderRelations := @p969_l8

abbrev p969_l9 := {p : ℤ × ℤ // p.2 ≠ 0}
abbrev FractionPair := p969_l9

theorem p969_l10 (p q : FractionPair) :
    (p.val.1 : ℚ) / p.val.2 = (q.val.1 : ℚ) / q.val.2 ↔
      p.val.1 * q.val.2 = p.val.2 * q.val.1 := by
  have hp : (p.val.2 : ℚ) ≠ 0 := by exact_mod_cast p.property
  have hq : (q.val.2 : ℚ) ≠ 0 := by exact_mod_cast q.property
  rw [div_eq_div_iff hp hq, mul_comm (q.val.1 : ℚ)]
  norm_cast
abbrev FractionEqualityByCrossProducts := p969_l10

theorem p969_l11 (R : α → α → Prop) :
    ∃! S : SetRel α α, ∀ x y, (x, y) ∈ S ↔ R x y := by
  refine ⟨{p | R p.1 p.2}, fun _ _ => Iff.rfl, ?_⟩
  intro S h
  apply Set.ext
  rintro ⟨x, y⟩
  exact h x y
abbrev RelationAsOrderedPairs := @p969_l11

theorem p969_l16 (S : SetRel α α) :
    ∃! R : α → α → Prop, ∀ x y, R x y ↔ (x, y) ∈ S := by
  refine ⟨fun x y => (x, y) ∈ S, fun _ _ => Iff.rfl, ?_⟩
  intro R h
  funext x y
  exact propext (h x y)
abbrev OrderedPairsAsRelation := @p969_l16

theorem p976_l13 (R : α → α → Prop) :
    Equivalence R ↔ (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧
      (∀ x y z, R x y → R y z → R x z) := by
  constructor
  · intro h
    exact ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩
  · rintro ⟨hr, hs, ht⟩
    refine ⟨hr, ?_, ?_⟩
    · intro x y
      exact hs x y
    · intro x y z
      exact ht x y z
abbrev EquivalenceRelationCriteria := @p976_l13

theorem exercise_A_2_12_a :
    Equivalence (fun p q : FractionPair => p.val.1 * q.val.2 = p.val.2 * q.val.1) := by
  refine ⟨fun p => (p969_l10 p p).mp rfl, ?_, ?_⟩
  · intro p q h
    exact (p969_l10 q p).mp ((p969_l10 p q).mpr h).symm
  · intro p q r h k
    exact (p969_l10 p r).mp (((p969_l10 p q).mpr h).trans ((p969_l10 q r).mpr k))
abbrev EquivalentFractionPairs := exercise_A_2_12_a

theorem exercise_A_2_12_b :
    ∃ R : FractionPair → FractionPair → Prop,
      (∀ p, R p p) ∧ (∀ p q r, R p q → R q r → R p r) ∧ ¬ Equivalence R := by
  refine ⟨fun p q => p.val.1 ≤ q.val.1, fun _ => le_rfl, fun _ _ _ => le_trans, ?_⟩
  intro h
  let p : FractionPair := ⟨(0, 1), one_ne_zero⟩
  let q : FractionPair := ⟨(1, 1), one_ne_zero⟩
  have hqp := ((p976_l13 _).mp h).2.1 p q (show (0 : ℤ) ≤ 1 by decide)
  exact (not_le.mpr (show (0 : ℤ) < 1 by decide)) hqp
abbrev NumeratorOrderNotSymmetric := exercise_A_2_12_b

private theorem equalValuesEquivalence (f : α → β) : Equivalence (fun x y => f x = f y) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro x y h
    exact h.symm
  · intro x y z h k
    exact h.trans k

theorem exercise_A_2_12_c :
    (∃ R : ℕ+ → ℕ+ → Prop, Equivalence R ∧ R 1 3 ∧ (1 : ℕ+) ≠ 3 ∧ ¬ R 1 2) ∧
    (∃ R : ℤ → ℤ → Prop, Equivalence R ∧ R 1 3 ∧ (1 : ℤ) ≠ 3 ∧ ¬ R 1 2) := by
  constructor
  · exact ⟨fun x y => x.val % 2 = y.val % 2, equalValuesEquivalence (fun x : ℕ+ => x.val % 2),
      by decide, by decide, by decide⟩
  · exact ⟨fun x y => x % 2 = y % 2, equalValuesEquivalence (fun x : ℤ => x % 2),
      by decide, by decide, by decide⟩
abbrev NontrivialParityRelations := exercise_A_2_12_c

-- A same-type membership relation models the proposed unrestricted comprehension.
theorem exercise_A_2_13 (M : α → α → Prop) :
    (∀ S₁, (∀ S, M S S₁) → M S₁ S₁) ∧
    (∀ S₂, (∀ S, M S S₂ ↔ ¬ M S S) → ((M S₂ S₂ → ¬ M S₂ S₂) ∧
      (¬ M S₂ S₂ → M S₂ S₂))) ∧ ¬ ∃ S₂, ∀ S, M S S₂ ↔ ¬ M S S := by
  refine ⟨fun S h => h S, fun S h => ⟨(h S).mp, (h S).mpr⟩, ?_⟩
  rintro ⟨S, h⟩
  have hn : ¬ M S S := fun hs => (h S).mp hs hs
  exact hn ((h S).mpr hn)
abbrev RussellComprehensionContradiction := @exercise_A_2_13

theorem note_388 (M : α → α → Prop) :
    ¬ (∀ P : α → Prop, ∃ A, ∀ x, M x A ↔ P x) := by
  intro h
  exact (exercise_A_2_13 M).2.2 (h fun x => ¬ M x x)
abbrev UnrestrictedComprehensionFails := @note_388

end Bruckner.ElementaryRealAnalysis.AppendixA
