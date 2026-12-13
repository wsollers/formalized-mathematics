import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.Tactic.Choose

/-! §1.4.2 and Exercise 2. Internal sets, including pairs and sets of functions,
live in `ZFSet`; the properties below are theorems about that model. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open ZFSet

universe u

theorem axiom_1_4_1 (A B : ZFSet.{u}) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  ⟨by rintro rfl x; rfl,ZFSet.ext⟩

theorem axiom_1_4_2 (A : ZFSet.{u}) (P : ZFSet.{u} → Prop) :
    ∃ B : ZFSet.{u}, ∀ x, x ∈ B ↔ x ∈ A ∧ P x := ⟨A.sep P,fun _ => mem_sep⟩

theorem p048_l39 (X Y : ZFSet.{u}) :
    X.sep (fun x => x ≠ x) = ∅ ∧ X.sep (fun x => x ≠ x) = Y.sep (fun y => y ≠ y) := by
  constructor <;> apply ZFSet.ext <;> simp

theorem p049_l06 (A B x : ZFSet.{u}) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := mem_sdiff

theorem axiom_1_4_3 (M : ZFSet.{u}) :
    ∃ U : ZFSet.{u}, ∀ x, x ∈ U ↔ ∃ X ∈ M, x ∈ X := ⟨⋃₀ M,fun _ => mem_sUnion⟩

theorem p049_l18 (M x : ZFSet.{u}) :
    (x ∈ ⋂₀ M ↔ x ∈ ⋃₀ M ∧ ∀ A ∈ M, x ∈ A) ∧ ⋂₀ (∅ : ZFSet.{u}) = ∅ :=
  ⟨mem_sep,sInter_empty⟩

theorem axiom_1_4_4 (X Y : ZFSet.{u}) :
    (∃ P : ZFSet.{u}, ∀ z, z ∈ P ↔ z = X ∨ z = Y) ∧ ({X,X} : ZFSet) = {X} :=
  ⟨⟨{X,Y},fun _ => mem_pair⟩,pair_eq_singleton _⟩

theorem p049_l34 (x y z w : ZFSet.{u}) :
    pair x y = ({{x,x},{x,y}} : ZFSet) ∧ (pair x y = pair z w ↔ x = z ∧ y = w) :=
  ⟨by rw [pair_eq_singleton] <;> rfl,pair_inj⟩

theorem axiom_1_4_5 (X : ZFSet.{u}) : ∃ P : ZFSet.{u}, ∀ Y, Y ∈ P ↔ Y ⊆ X :=
  ⟨powerset X,fun _ => mem_powerset⟩

theorem exercise_1_4_2_a_obstruction :
    ∃ X Y x y : ZFSet.{u}, x ∈ X ∧ y ∈ Y ∧
      pair x y ∉ powerset (powerset X ∪ powerset Y) := by
  let a : ZFSet.{u} := ∅
  let b : ZFSet.{u} := {a}
  have ne : a ≠ b := by
    intro h
    have m : a ∈ b := mem_singleton.mpr rfl
    rw [← h] at m
    exact notMem_empty a m
  refine ⟨{a},{b},a,b,mem_singleton.mpr rfl,mem_singleton.mpr rfl,fun h => ?_⟩
  have e := mem_powerset.mp h (show ({a,b} : ZFSet) ∈ pair a b from mem_pair.mpr (.inr rfl))
  rcases mem_union.mp e with l|r
  · exact ne (mem_singleton.mp (mem_powerset.mp l (mem_pair.mpr (.inr rfl)))).symm
  · exact ne (mem_singleton.mp (mem_powerset.mp r (mem_pair.mpr (.inl rfl))))

theorem exercise_1_4_2_a_corrected {X Y x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ Y) :
    pair x y ∈ powerset (powerset (X ∪ Y)) := by
  apply mem_powerset.mpr
  intro t ht
  apply mem_powerset.mpr
  intro z hz
  change t ∈ ({{x},{x,y}} : ZFSet) at ht
  rcases mem_pair.mp ht with rfl|rfl
  · rw [mem_singleton.mp hz]; exact mem_union.mpr (.inl hx)
  · rcases mem_pair.mp hz with rfl|rfl
    · exact mem_union.mpr (.inl hx)
    · exact mem_union.mpr (.inr hy)

theorem p049_l43_corrected (X Y : ZFSet.{u}) :
    ZFSet.prod X Y = (powerset (powerset (X ∪ Y))).sep
      (fun z => ∃ x ∈ X, ∃ y ∈ Y, z = pair x y) := by
  apply ZFSet.ext
  intro z
  rw [mem_prod,mem_sep]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  exact exercise_1_4_2_a_corrected hx hy

theorem p049_l58 (X : ZFSet.{u}) : ∃ Y ∈ powerset X, Y ∉ X := by
  by_contra h
  have sub : powerset X ⊆ X := fun y hy => Classical.byContradiction fun n => h ⟨y,hy,n⟩
  have le := card_mono sub
  rw [card_powerset] at le
  exact (Cardinal.cantor _).not_ge le

theorem p049_l62 (X : ZFSet.{u}) : insert X X = X ∪ ({X} : ZFSet) := by
  apply ZFSet.ext; simp [or_comm]

def p050_l04 (M : ZFSet.{u}) := (∅ : ZFSet) ∈ M ∧ ∀ x ∈ M, insert x x ∈ M

theorem axiom_1_4_6 : ∃ M : ZFSet.{u}, p050_l04 M :=
  ⟨omega,omega_zero,fun _ h => omega_succ h⟩

theorem axiom_1_4_7 (X : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u} → Prop)
    (h : ∀ x ∈ X, ∃! y, F x y) :
    ∃ R : ZFSet.{u}, ∀ y, y ∈ R ↔ ∃ x ∈ X, F x y := by
  choose g hg using fun x : X => (h x.val x.property).exists
  refine ⟨ZFSet.range g,fun y => ?_⟩
  rw [mem_range]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,hg x⟩
  · rintro ⟨x,hx,e⟩; exact ⟨⟨x,hx⟩,(h x hx).unique (hg ⟨x,hx⟩) e⟩

theorem axiom_1_4_8 (M : ZFSet.{u}) (hne : ∀ X ∈ M, ∃ x, x ∈ X)
    (dis : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → A ∩ B = (∅ : ZFSet)) :
    ∃ C : ZFSet.{u}, ∀ X ∈ M, ∃! x, x ∈ X ∧ x ∈ C := by
  choose f hf using fun X : M => hne X.val X.property
  refine ⟨ZFSet.range f,fun X hX =>
    ⟨f ⟨X,hX⟩,⟨hf _,mem_range_self _⟩,fun y h => ?_⟩⟩
  obtain ⟨Y,rfl⟩ := mem_range.mp h.2
  have e : X = Y.val := by
    by_contra n
    have hy : f Y ∈ X ∩ Y.val := mem_inter.mpr ⟨h.1,hf Y⟩
    rw [dis X hX Y.val Y.property n] at hy
    exact notMem_empty _ hy
  exact congrArg f (Subtype.ext e.symm)

theorem exercise_1_4_2_b (X Y : ZFSet.{u}) :
    ∃ M : ZFSet.{u}, ∀ f, f ∈ M ↔ IsFunc X Y f := ⟨funs X Y,fun _ => mem_funs⟩

theorem exercise_1_4_2_c (R : ZFSet.{u}) :
    ∃ A B : ZFSet.{u}, (∀ x, x ∈ A ↔ ∃ y, pair x y ∈ R) ∧
      (∀ y, y ∈ B ↔ ∃ x, pair x y ∈ R) := by
  let D := ⋃₀ (⋃₀ R)
  have h (x y : ZFSet.{u}) (e : pair x y ∈ R) : x ∈ D ∧ y ∈ D := by
    have p : ({x,y} : ZFSet) ∈ ⋃₀ R :=
      mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) e
    exact ⟨mem_sUnion_of_mem (mem_pair.mpr (.inl rfl)) p,
      mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) p⟩
  refine ⟨D.sep (fun x => ∃ y, pair x y ∈ R),D.sep (fun y => ∃ x, pair x y ∈ R),?_,?_⟩
  · intro x; rw [mem_sep]
    exact ⟨And.right,fun ⟨y,e⟩ => ⟨(h x y e).1,y,e⟩⟩
  · intro y; rw [mem_sep]
    exact ⟨And.right,fun ⟨x,e⟩ => ⟨(h x y e).2,x,e⟩⟩

abbrev SetExtensionality := @axiom_1_4_1
abbrev SetSeparation := @axiom_1_4_2
abbrev UniqueEmptySet := @p048_l39
abbrev InternalDifference := @p049_l06
abbrev UnionExistence := @axiom_1_4_3
abbrev BoundedIntersection := @p049_l18
abbrev PairingExistence := @axiom_1_4_4
abbrev KuratowskiPair := @p049_l34
abbrev PowerSetExistence := @axiom_1_4_5
abbrev MixedPairObstruction := @exercise_1_4_2_a_obstruction
abbrev MixedPairBound := @exercise_1_4_2_a_corrected
abbrev ProductBySeparation := @p049_l43_corrected
abbrev MissingSubset := @p049_l58
abbrev SetSuccessor := @p049_l62
abbrev InductiveSet := @p050_l04
abbrev InfinityWitness := @axiom_1_4_6
abbrev ReplacementRange := @axiom_1_4_7
abbrev DisjointFamilyChoice := @axiom_1_4_8
abbrev InternalMappingSet := @exercise_1_4_2_b
abbrev InternalCoordinateSets := @exercise_1_4_2_c

end Zoerich.MathematicalAnalysis1.Chapter01
