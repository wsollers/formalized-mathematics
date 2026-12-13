import Mathlib.Data.Set.Prod
import Mathlib.Logic.Equiv.Prod
import Tao.Analysis1.Chapter03.Russell

/-! §3.5. Pairs as products and as sets. -/

namespace Tao.Analysis1.Chapter03

variable {X Y Z : Type*}

theorem definition_3_5_1 (x x' : X) (y y' : Y) :
    (x,y) = (x',y') ↔ x = x' ∧ y = y' := ⟨Prod.mk.inj, by rintro ⟨rfl,rfl⟩; rfl⟩

abbrev PairEquality := @definition_3_5_1

theorem p079_l16 : ((3,5) : ℕ × ℕ) = (2+1,3+2) ∧
    ((3,5) : ℕ × ℕ) ≠ (5,3) ∧ ((3,5) : ℕ × ℕ) ≠ (3,3) ∧
    ((3,5) : ℕ × ℕ) ≠ (2,5) ∧ ({3,5} : Set ℕ) = {5,3} := by
  refine ⟨rfl, by decide, by decide, by decide, ?_⟩
  ext; simp [or_comm]

abbrev PairOrderMatters := p079_l16

abbrev exercise_3_5_1_code := @ZFSet.pair

abbrev KuratowskiPair := @exercise_3_5_1_code

theorem exercise_3_5_1_examples (one two : ZFSet.{0}) :
    ZFSet.pair one two = {{one},{one,two}} ∧ ZFSet.pair two one = {{two},{two,one}} ∧
    ZFSet.pair one one = {{one}} :=
  ⟨rfl, rfl, by simp only [ZFSet.pair, ZFSet.pair_eq_singleton]⟩

abbrev EncodeUnitsAndReversal := exercise_3_5_1_examples

theorem exercise_3_5_1 (x y a b : ZFSet.{0}) :
    ZFSet.pair x y = ZFSet.pair a b ↔ x = a ∧ y = b := ZFSet.pair_inj

abbrev KuratowskiCoordinates := exercise_3_5_1

theorem remark_3_5_2 (x y : ZFSet.{0}) :
    ∃ z : ZFSet.{0}, ∀ a b, z = ZFSet.pair a b ↔ x = a ∧ y = b :=
  ⟨_, exercise_3_5_1 x y⟩

abbrev PairExistsWithoutNewPrimitives := remark_3_5_2

theorem exercise_3_5_1_product (A B : ZFSet.{0}) :
    ∃ C : ZFSet.{0}, ∀ z, z ∈ C ↔ ∃ a ∈ A, ∃ b ∈ B, z = ZFSet.pair a b :=
  ⟨ZFSet.prod A B, fun _ => ZFSet.mem_prod⟩

abbrev ProductOfPureSets := exercise_3_5_1_product

theorem exercise_3_5_1_challenge (x y a b : ZFSet.{0}) :
    ({x,{x,y}} : ZFSet.{0}) = {a,{a,b}} ↔ x = a ∧ y = b := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have hx : x = a ∨ x = ({a,b} : ZFSet.{0}) :=
    ZFSet.mem_pair.mp ((congrArg (x ∈ ·) h).mp (ZFSet.mem_pair.mpr (.inl rfl)))
  have ha : a = x ∨ a = ({x,y} : ZFSet.{0}) :=
    ZFSet.mem_pair.mp ((congrArg (a ∈ ·) h).mpr (ZFSet.mem_pair.mpr (.inl rfl)))
  have e : x = a := by
    rcases hx with e | e
    · exact e
    rcases ha with k | k
    · exact k.symm
    have m : a ∈ x := by rw [e]; exact ZFSet.mem_pair.mpr (.inl rfl)
    have n : x ∈ a := by rw [k]; exact ZFSet.mem_pair.mpr (.inl rfl)
    exact (exercise_3_2_2_pair a x).elim (fun u => (u m).elim) (fun u => (u n).elim)
  subst a
  have q : ({x,y} : ZFSet.{0}) = {x,b} := by
    have m : ({x,y} : ZFSet.{0}) ∈ ({x,{x,b}} : ZFSet.{0}) :=
      (congrArg (({x,y} : ZFSet.{0}) ∈ ·) h).mp (ZFSet.mem_pair.mpr (.inr rfl))
    rcases ZFSet.mem_pair.mp m with k | k
    · exact (exercise_3_2_2_self x ((congrArg (x ∈ ·) k).mp (ZFSet.mem_pair.mpr (.inl rfl)))).elim
    · exact k
  exact (exercise_3_5_1 x y x b).mp (congrArg (fun z : ZFSet.{0} => ({{x},z} : ZFSet.{0})) q)

abbrev AlternativePairByRegularity := exercise_3_5_1_challenge

theorem definition_3_5_4 (A : Set X) (B : Set Y) (p : X × Y) :
    p ∈ A ×ˢ B ↔ ∃ x ∈ A, ∃ y ∈ B, p = (x,y) :=
  ⟨fun h => ⟨_, h.1, _, h.2, rfl⟩, by rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨hx,hy⟩⟩

abbrev ProductByCoordinates := @definition_3_5_4

theorem remark_3_5_5 (A : Set X) (B : Set Y) :
    ∃ C : Set (X × Y), ∀ p, p ∈ C ↔ ∃ x ∈ A, ∃ y ∈ B, p = (x,y) :=
  ⟨_, definition_3_5_4 A B⟩

abbrev ProductExists := @remark_3_5_5

theorem example_3_5_6 :
    let A : Set ℕ := {1,2}
    let B : Set ℕ := {3,4,5}
    A ×ˢ B = {(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)} ∧
    B ×ˢ A = {(3,1),(4,1),(5,1),(3,2),(4,2),(5,2)} ∧ A ×ˢ B ≠ B ×ˢ A := by
  intro A B
  refine ⟨?_, ?_, fun h => ?_⟩
  · ext ⟨x,y⟩; simp [A,B] <;> tauto
  · ext ⟨x,y⟩; simp [A,B] <;> tauto
  · have : (1,3) ∈ B ×ˢ A := by rw [← h]; simp [A,B]
    simp [A,B] at this

abbrev TwoOrdersOfSixPairs := example_3_5_6

theorem p080_l11 (f : X × Y → Z) (g : X → Y → Z) (m n : ℕ) :
    Function.uncurry (Function.curry f) = f ∧ Function.curry (Function.uncurry g) = g ∧
    Function.uncurry Nat.add (m,n) = m+n := ⟨rfl,rfl,rfl⟩

abbrev PairInputAndTwoArguments := @p080_l11

theorem exercise_3_5_3_pair (u v w : X × Y) :
    u = u ∧ (u = v → v = u) ∧ (u = v → v = w → u = w) :=
  ⟨rfl, Eq.symm, Eq.trans⟩

abbrev PairEqualityLaws := @exercise_3_5_3_pair

theorem exercise_3_5_4 (A : Set X) (B C : Set Y) :
    A ×ˢ (B ∪ C) = A ×ˢ B ∪ A ×ˢ C ∧ A ×ˢ (B ∩ C) = A ×ˢ B ∩ A ×ˢ C ∧
    A ×ˢ (B \ C) = A ×ˢ B \ A ×ˢ C := by
  refine ⟨Set.prod_union, Set.prod_inter, ?_⟩
  ext ⟨x,y⟩; simp only [Set.mem_prod, Set.mem_sdiff]; tauto

abbrev DistributeLeftProduct := @exercise_3_5_4

theorem exercise_3_5_4_reversed (A : Set X) (B C : Set Y) :
    (B ∪ C) ×ˢ A = B ×ˢ A ∪ C ×ˢ A ∧ (B ∩ C) ×ˢ A = B ×ˢ A ∩ C ×ˢ A ∧
    (B \ C) ×ˢ A = B ×ˢ A \ C ×ˢ A := by
  refine ⟨Set.union_prod, Set.inter_prod, ?_⟩
  ext ⟨x,y⟩; simp only [Set.mem_prod, Set.mem_sdiff]; tauto

abbrev DistributeRightProduct := @exercise_3_5_4_reversed

variable (A : Set X) (B : Set Y) (C : Set X) (D : Set Y)

theorem exercise_3_5_5 : A ×ˢ B ∩ C ×ˢ D = (A ∩ C) ×ˢ (B ∩ D) := Set.prod_inter_prod

abbrev IntersectRectangles := @exercise_3_5_5

theorem exercise_3_5_5_counterexamples :
    let S : Set ℕ := {0}
    let T : Set ℕ := {1}
    S ×ˢ S ∪ T ×ˢ T ≠ (S ∪ T) ×ˢ (S ∪ T) ∧
    S ×ˢ S \ S ×ˢ T ≠ (S \ S) ×ˢ (S \ T) := by
  intro S T
  constructor
  · intro e; have h := congrArg ((0,1) ∈ ·) e; simp [S,T] at h
  · intro e; have h := congrArg ((0,0) ∈ ·) e; simp [S,T] at h

abbrev UnionAndDifferenceFailCoordinatewise := exercise_3_5_5_counterexamples

theorem exercise_3_5_6 (a : A.Nonempty) (b : B.Nonempty) (_c : C.Nonempty) (_d : D.Nonempty) :
    (A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D) ∧ (A ×ˢ B = C ×ˢ D ↔ A = C ∧ B = D) :=
  ⟨Set.prod_subset_prod_iff' (a.prod b), Set.prod_eq_prod_iff_of_nonempty (a.prod b)⟩

abbrev CompareNonemptyRectangles := @exercise_3_5_6

theorem exercise_3_5_6_empty :
    (A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D ∨ A = ∅ ∨ B = ∅) ∧
    (A ×ˢ B = C ×ˢ D ↔ A = C ∧ B = D ∨ (A = ∅ ∨ B = ∅) ∧ (C = ∅ ∨ D = ∅)) :=
  ⟨Set.prod_subset_prod_iff, Set.prod_eq_prod_iff⟩

abbrev EmptyFactorAlternatives := @exercise_3_5_6_empty

theorem exercise_3_5_6_counterexample :
    (∅ : Set ℕ) ×ˢ ({1} : Set ℕ) = (∅ : Set ℕ) ×ˢ (∅ : Set ℕ) ∧
    ¬ ({1} : Set ℕ) ⊆ ∅ := by simp

abbrev EmptyFactorHidesDifference := exercise_3_5_6_counterexample

theorem exercise_3_5_7 (f : Z → X) (g : Z → Y) :
    ∃! h : Z → X × Y, Prod.fst ∘ h = f ∧ Prod.snd ∘ h = g :=
  ⟨fun z => (f z,g z), ⟨rfl,rfl⟩, fun h k => funext fun z =>
    Prod.ext (congrFun k.1 z) (congrFun k.2 z)⟩

abbrev PairMapsByProjections := @exercise_3_5_7

theorem exercise_3_5_9 (S : X → Set Z) (T : Y → Set Z) :
    (⋃ i, S i) ∩ (⋃ j, T j) = ⋃ p : X × Y, S p.1 ∩ T p.2 := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨by rintro ⟨⟨i,h⟩, j,k⟩; exact ⟨(i,j),h,k⟩,
    by rintro ⟨⟨i,j⟩,h,k⟩; exact ⟨⟨i,h⟩,j,k⟩⟩

abbrev IntersectIndexedUnions := @exercise_3_5_9

end Tao.Analysis1.Chapter03
