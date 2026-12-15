import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! §1.1. Membership, Boolean operations and Cartesian products. -/

namespace Bartle.RealAnalysis.Chapter01

open Set
variable {α β : Type*} (A B C : Set α)

theorem p013_l46 (x : α) : x ∉ A ↔ ¬ x ∈ A := Iff.rfl

theorem p013_l51 : (A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B) ∧ (B ⊇ A ↔ A ⊆ B) :=
  ⟨⟨fun h x hx => h hx, fun h _ hx => h _ hx⟩, Iff.rfl⟩

theorem p013_l54 : A ⊂ B ↔ A ⊆ B ∧ ∃ x ∈ B, x ∉ A := ssubset_iff_exists

theorem definition_1_1_1 : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  ⟨by rintro rfl x; rfl, Set.ext⟩

theorem p014_l06 : A = B ↔ A ⊆ B ∧ B ⊆ A := Set.Subset.antisymm_iff

abbrev p014_l09 (P : α → Prop) := {x ∈ A | P x}

abbrev p014_l22 := ℕ+

abbrev p014_l24 := ℤ

theorem p014_l26 : {q : ℚ | ∃ m n : ℤ, n ≠ 0 ∧ q = (m : ℚ) / n} = univ := by
  refine eq_univ_of_forall fun q => ⟨q.num, q.den, ?_, ?_⟩
  · exact_mod_cast q.den_ne_zero
  · simpa using q.num_div_den.symm

abbrev p014_l27 := ℝ

theorem example_1_1_2_a :
    {x : ℕ | 0 < x ∧ (x : ℤ)^2 - 3*(x : ℤ) + 2 = 0} = {1, 2} := by
  ext x
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  rw [show (x : ℤ)^2 - 3*(x : ℤ) + 2 = ((x : ℤ) - 1)*((x : ℤ) - 2) by ring, mul_eq_zero]
  omega

theorem example_1_1_2_b_even :
    {n : ℕ | 0 < n ∧ Even n} = (fun k => 2*k) '' Ioi (0 : ℕ) := by
  ext n
  constructor
  · rintro ⟨h,k,hk⟩
    exact ⟨k, show 0 < k by omega, by dsimp only; omega⟩
  · rintro ⟨k,hk,rfl⟩
    change 0 < k at hk
    exact ⟨by dsimp only; omega, k, by dsimp only; omega⟩

theorem example_1_1_2_b_odd :
    {n : ℕ | 0 < n ∧ Odd n} = (fun k => 2*k-1) '' Ioi (0 : ℕ) := by
  ext n
  constructor
  · rintro ⟨h,k,hk⟩
    exact ⟨k+1, Nat.succ_pos _, by dsimp only; omega⟩
  · rintro ⟨k,hk,rfl⟩
    change 0 < k at hk
    exact ⟨by dsimp only; omega, k-1, by dsimp only; omega⟩

abbrev definition_1_1_3_a := A ∪ B

abbrev definition_1_1_3_b := A ∩ B

abbrev definition_1_1_3_c := A \ B

theorem figure_1_1_1 (x : α) :
    (x ∈ definition_1_1_3_a A B ↔ x ∈ A ∨ x ∈ B) ∧
    (x ∈ definition_1_1_3_b A B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ definition_1_1_3_c A B ↔ x ∈ A ∧ x ∉ B) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem p015_l29 : A = ∅ ↔ ∀ x, x ∉ A := eq_empty_iff_forall_notMem

theorem p015_l30 : Disjoint A B ↔ A ∩ B = ∅ := disjoint_iff_inter_eq_empty

theorem theorem_1_1_4_a : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_inter_iff]
  tauto

theorem theorem_1_1_4_b : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  classical
  ext x
  simp only [mem_sdiff, mem_union, mem_inter_iff]
  tauto

theorem p015_l53 (n : ℕ) (s : Fin n → Set α) (x : α) :
    (x ∈ ⋃ i, s i ↔ ∃ i, x ∈ s i) ∧ (x ∈ ⋂ i, s i ↔ ∀ i, x ∈ s i) :=
  ⟨mem_iUnion, mem_iInter⟩

theorem p015_l58 (s : ℕ+ → Set α) (x : α) :
    (x ∈ ⋃ i, s i ↔ ∃ i, x ∈ s i) ∧ (x ∈ ⋂ i, s i ↔ ∀ i, x ∈ s i) :=
  ⟨mem_iUnion, mem_iInter⟩

abbrev definition_1_1_5 (D : Set β) (_ha : A.Nonempty) (_hd : D.Nonempty) := A ×ˢ D

theorem p016_l22 :
    ({1,2,3} : Set ℝ) ×ˢ ({1,5} : Set ℝ) =
      {(1,1),(1,5),(2,1),(2,5),(3,1),(3,5)} := by
  ext ⟨x,y⟩
  simp only [mem_prod, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  tauto

theorem figure_1_1_2 (D : Set β) (p : α × β) :
    p ∈ A ×ˢ D ↔ p.1 ∈ A ∧ p.2 ∈ D := Iff.rfl

theorem figure_1_1_3 :
    Icc (1 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 1 ∪ Icc 2 3) =
      (Icc 1 2 ×ˢ Icc 0 1) ∪ (Icc 1 2 ×ˢ Icc 2 3) := prod_union

theorem p016_l37 :
    let f := fun x : ℝ => x^2 + 3*x - 5
    f 0 = -5 ∧ f 1 = -1 ∧ f 5 = 35 := by norm_num

abbrev MembershipNotation := @p013_l46
abbrev SubsetNotation := @p013_l51
abbrev ProperSubsetWitness := @p013_l54
abbrev EqualityByMembership := @definition_1_1_1
abbrev MutualInclusion := @p014_l06
abbrev BoundedComprehension := @p014_l09
abbrev PositiveNaturals := @p014_l22
abbrev Integers := @p014_l24
abbrev RationalQuotients := @p014_l26
abbrev RealNumbers := @p014_l27
abbrev NaturalQuadraticRoots := @example_1_1_2_a
abbrev EvenParameterization := @example_1_1_2_b_even
abbrev OddParameterization := @example_1_1_2_b_odd
abbrev InclusiveUnion := @definition_1_1_3_a
abbrev Intersection := @definition_1_1_3_b
abbrev RelativeComplement := @definition_1_1_3_c
abbrev ThreeShadings := @figure_1_1_1
abbrev EmptyMembership := @p015_l29
abbrev DisjointIntersection := @p015_l30
abbrev RelativeDeMorganUnion := @theorem_1_1_4_a
abbrev RelativeDeMorganIntersection := @theorem_1_1_4_b
abbrev FiniteFamilyOperations := @p015_l53
abbrev CountableFamilyOperations := @p015_l58
abbrev CartesianProduct := @definition_1_1_5
abbrev SixPoints := @p016_l22
abbrev ProductCoordinates := @figure_1_1_2
abbrev SeparatedRectangles := @figure_1_1_3
abbrev EarlyFormula := @p016_l37

end Bartle.RealAnalysis.Chapter01
