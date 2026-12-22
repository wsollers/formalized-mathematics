import Mathlib.SetTheory.ZFC.Basic

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter01

theorem p012_l14 {A B : ZFSet} (same : ∀ x, x ∈ A ↔ x ∈ B) : A = B := ZFSet.ext same
abbrev ExtensionalityPrinciple := @p012_l14

theorem p012_l38 {A : ZFSet} (h : ∀ x, x ∉ A) : A = ∅ := (ZFSet.eq_empty A).mpr h
abbrev UniqueEmpty := @p012_l38

theorem p013_l03 : ({∅} : ZFSet.{0}) ≠ ∅ := by
  intro h
  exact (ZFSet.not_nonempty_empty (h ▸ ZFSet.singleton_nonempty ∅))
abbrev EmptySingletonNotEmpty := @p013_l03

theorem p013_l16 (x A B : ZFSet.{0}) : (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧
    (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) := ⟨ZFSet.mem_union, ZFSet.mem_inter⟩
abbrev UnionAndIntersection := @p013_l16

def p013_l23 (A B : ZFSet.{0}) : Prop := A ∩ B = ∅
abbrev DisjointSets := @p013_l23

theorem p013_l26 (A B : ZFSet.{0}) : A ⊆ B ↔ ∀ ⦃x⦄, x ∈ A → x ∈ B := ZFSet.subset_def
abbrev Inclusion := @p013_l26

theorem p013_l28 (A : ZFSet.{0}) : ∅ ⊆ A := ZFSet.empty_subset A
abbrev EmptyIsLeast := @p013_l28

theorem p014_l09 : (∅ : ZFSet.{0}) ⊆ ∅ ∧ (∅ : ZFSet.{0}) ∉ (∅ : ZFSet.{0}) :=
  ⟨ZFSet.empty_subset _, ZFSet.notMem_empty _⟩
abbrev SubsetNotMember := @p014_l09

theorem p014_l11 : ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) ∧ ¬ ({∅} : ZFSet.{0}) ⊆ {{∅}} := by
  refine ⟨ZFSet.mem_singleton.mpr rfl, ?_⟩
  intro h
  exact p013_l03 (ZFSet.mem_singleton.mp (h (ZFSet.mem_singleton.mpr rfl))).symm
abbrev MemberNotSubset := @p014_l11

theorem p016_l06 : ¬ ∃ A : ZFSet, ∀ x, x ∈ A ↔ x ∉ x := by
  rintro ⟨A, h⟩
  have hn : A ∉ A := fun ha => (h A).mp ha ha
  exact hn ((h A).mpr hn)
abbrev RussellObstruction := @p016_l06

theorem exercise_1_2 : ({∅} : ZFSet.{0}) ≠ ∅ ∧ ({{∅}} : ZFSet.{0}) ≠ ∅ ∧ ({{∅}} : ZFSet.{0}) ≠ {∅} := by
  refine ⟨p013_l03, ?_, fun h => p013_l03 (ZFSet.singleton_inj.mp h)⟩
  intro h
  exact (ZFSet.not_nonempty_empty (h ▸ ZFSet.singleton_nonempty {∅}))
abbrev FirstThreeDistinct := @exercise_1_2

theorem exercise_1_3 {B C : ZFSet} (h : B ⊆ C) : B.powerset ⊆ C.powerset := by
  intro x hx
  exact ZFSet.mem_powerset.mpr fun _ hy => h (ZFSet.mem_powerset.mp hx hy)
abbrev MonotonePowerSet := @exercise_1_3

theorem exercise_1_4 {x y B : ZFSet} (hx : x ∈ B) (hy : y ∈ B) :
    ({{x}, {x, y}} : ZFSet.{0}) ∈ B.powerset.powerset := by
  apply ZFSet.mem_powerset.mpr
  intro a ha
  apply ZFSet.mem_powerset.mpr
  intro b hb
  rcases ZFSet.mem_pair.mp ha with rfl | rfl
  · rw [ZFSet.mem_singleton.mp hb]
    exact hx
  · rcases ZFSet.mem_pair.mp hb with rfl | rfl
    · exact hx
    · exact hy
abbrev PairInDoublePowerSet := @exercise_1_4

abbrev p020_l15 := Set ZFSet
abbrev ClassPredicate := @p020_l15

end Enderton.ElementsOfSetTheory.Chapter01
