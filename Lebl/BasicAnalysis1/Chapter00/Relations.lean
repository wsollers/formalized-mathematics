import Mathlib.Algebra.Field.Rat
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! §0.3.4. The points labelled 1,2,3 in the finite relations are
respectively 0,1,2 in `Fin 3`. Fraction denominators are strictly positive. -/

namespace Lebl.BasicAnalysis1.Chapter00

open Set

variable {α : Type*}

theorem p016_l18 (a b c : α) :
    (1 : ℕ) < 2 ∧ (1 : ℚ) / 2 = 2 / 4 ∧ ({a, c} : Set α) ⊆ {a, b, c} := by
  refine ⟨by decide, by norm_num, ?_⟩
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at *
  tauto

abbrev ExamplesOfComparisons := @p016_l18

abbrev definition_0_3_19 (R : Set (α × α)) (x y : α) : Prop := (x, y) ∈ R

abbrev BinaryRelationFromPairs := @definition_0_3_19

theorem example_0_3_20 :
    {p : Fin 3 × Fin 3 | p.1 < p.2} = {(0, 1), (0, 2), (1, 2)} ∧
    ((0 : Fin 3) < 1 ∧ ¬ (2 : Fin 3) < 0) ∧
    {p : Fin 3 × Fin 3 | p.1 = p.2} = {(0, 0), (1, 1), (2, 2)} ∧
    let D : Set (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 0)}
    (0, 1) ∈ D ∧ (2, 0) ∈ D ∧ (0, 2) ∉ D := by
  refine ⟨?_, by decide, ?_, by norm_num <;> decide⟩ <;> ext ⟨x,y⟩ <;>
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] <;> omega

abbrev ThreePointRelations := example_0_3_20

theorem definition_0_3_21 (R : α → α → Prop) :
    Equivalence R ↔ (∀ a, R a a) ∧ (∀ a b, R a b → R b a) ∧
      (∀ a b c, R a b → R b c → R a c) :=
  ⟨fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩,
   fun h => ⟨h.1, fun {_ _} => h.2.1 _ _, fun {_ _ _} => h.2.2 _ _ _⟩⟩

abbrev EquivalenceCriteria := @definition_0_3_21

def starRelation (i j : Fin 3) : Prop := i = 2 ↔ j = 2

theorem example_0_3_22 :
    (∀ a b c : Fin 3, a < b → b < c → a < c) ∧
    ¬(∀ a : Fin 3, a < a) ∧ ¬(∀ a b : Fin 3, a < b → b < a) ∧
    {p : Fin 3 × Fin 3 | p.1 ≤ p.2} = {(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)} ∧
    (∀ a : Fin 3, a ≤ a) ∧ (∀ a b c : Fin 3, a ≤ b → b ≤ c → a ≤ c) ∧
    ¬(∀ a b : Fin 3, a ≤ b → b ≤ a) ∧
    {p : Fin 3 × Fin 3 | starRelation p.1 p.2} = {(0,0), (0,1), (1,0), (1,1), (2,2)} ∧
    Equivalence starRelation := by
  refine ⟨fun _ _ _ _ _ => by omega, fun h => (by decide : ¬(0 : Fin 3) < 0) (h 0),
    fun h => (by decide : ¬(1 : Fin 3) < 0) (h 0 1 (by decide)), ?_,
    fun _ => by omega, fun _ _ _ _ _ => by omega,
    fun h => (by decide : ¬(1 : Fin 3) ≤ 0) (h 0 1 (by decide)), ?_,
    ⟨fun _ => Iff.rfl, fun {_ _} h => Iff.symm h, fun {_ _ _} h k => Iff.trans h k⟩⟩
  all_goals
    ext ⟨x,y⟩
    simp only [mem_setOf_eq, starRelation, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    omega

abbrev OrderRelationsAndStar := example_0_3_22

abbrev definition_0_3_23 (R : α → α → Prop) (a : α) := {x | R a x}

abbrev ClassOfRepresentative := @definition_0_3_23

theorem p017_l05 :
    definition_0_3_23 starRelation 0 = {0, 1} ∧
    definition_0_3_23 starRelation 1 = {0, 1} ∧
    definition_0_3_23 starRelation 2 = {2} ∧
    range (definition_0_3_23 starRelation) = {{0, 1}, {2}} := by
  have h0 : definition_0_3_23 starRelation 0 = {0, 1} := by
    ext x; simp [definition_0_3_23, starRelation]; omega
  have h1 : definition_0_3_23 starRelation 1 = {0, 1} := by
    ext x; simp [definition_0_3_23, starRelation]; omega
  have h2 : definition_0_3_23 starRelation 2 = {2} := by
    ext x; simp [definition_0_3_23, starRelation]
  refine ⟨h0, h1, h2, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl | h
    · exact ⟨0, h0⟩
    · exact ⟨2, h2.trans (mem_singleton_iff.mp h).symm⟩

abbrev TwoStarClasses := p017_l05

theorem p017_l07 (R : α → α → Prop) (a b c : α) :
    ((∀ x, R x x) → a ∈ definition_0_3_23 R a) ∧
    ((∀ x y, R x y → R y x) → b ∈ definition_0_3_23 R a → a ∈ definition_0_3_23 R b) ∧
    ((∀ x y z, R x y → R y z → R x z) →
      b ∈ definition_0_3_23 R a → c ∈ definition_0_3_23 R b → c ∈ definition_0_3_23 R a) :=
  ⟨fun h => h a, fun h => h a b, fun h => h a b c⟩

abbrev ClassMembershipRules := @p017_l07

theorem exercise_0_3_22 {R : α → α → Prop} (h : Equivalence R) (a : α) :
    (∃! S : Set α, S ∈ range (definition_0_3_23 R) ∧ a ∈ S) ∧
    ∀ b, R a b ↔ definition_0_3_23 R a = definition_0_3_23 R b := by
  have same {x y} (hxy : R x y) : definition_0_3_23 R x = definition_0_3_23 R y :=
    Set.ext fun _ => ⟨h.trans (h.symm hxy), h.trans hxy⟩
  constructor
  · refine ⟨definition_0_3_23 R a, ⟨⟨a, rfl⟩, h.refl a⟩, ?_⟩
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact same (show R x a from hx)
  · intro b
    refine ⟨same, fun he => ?_⟩
    change b ∈ definition_0_3_23 R a
    rw [he]
    exact h.refl b

abbrev UniqueClassAndEqualityCriterion := @exercise_0_3_22

theorem proposition_0_3_24 {R : α → α → Prop} (h : Equivalence R) :
    ∀ a, (∃! S : Set α, S ∈ range (definition_0_3_23 R) ∧ a ∈ S) ∧
      ∀ b, R a b ↔ definition_0_3_23 R a = definition_0_3_23 R b :=
  exercise_0_3_22 h

abbrev ClassesPartitionTheirDomain := @proposition_0_3_24

def fractionValue (x : ℤ × ℕ+) : ℚ := (x.1 : ℚ) / (x.2.val : ℚ)

def fractionRelation (x y : ℤ × ℕ+) : Prop :=
  x.1 * (y.2.val : ℤ) = (x.2.val : ℤ) * y.1

theorem p017_l14 (x y : ℤ × ℕ+) :
    fractionRelation x y ↔ fractionValue x = fractionValue y := by
  have hx : (x.2.val : ℚ) ≠ 0 := by exact_mod_cast x.2.2.ne'
  have hy : (y.2.val : ℚ) ≠ 0 := by exact_mod_cast y.2.2.ne'
  unfold fractionRelation fractionValue
  rw [div_eq_div_iff hx hy, mul_comm (x.2.val : ℤ) y.1]
  norm_cast

abbrev CrossProductsDetectFractionEquality := p017_l14

theorem exercise_0_3_23 : Equivalence fractionRelation := by
  apply (definition_0_3_21 _).mpr
  simp only [p017_l14]
  exact ⟨fun _ => trivial, fun _ _ => Eq.symm, fun _ _ _ => Eq.trans⟩

abbrev FractionEquivalence := exercise_0_3_23

def example_0_3_25 : Quotient (Setoid.ker fractionValue) ≃ ℚ :=
  Setoid.quotientKerEquivOfRightInverse fractionValue
    (fun q => (q.num, ⟨q.den, q.den_pos⟩)) (fun q => Rat.num_div_den q)

abbrev RationalClasses := example_0_3_25

theorem p017_l19 (x : ℤ × ℕ+) :
    example_0_3_25 (Quotient.mk (Setoid.ker fractionValue) x) = fractionValue x := rfl

abbrev FractionClassValue := p017_l19

end Lebl.BasicAnalysis1.Chapter00
