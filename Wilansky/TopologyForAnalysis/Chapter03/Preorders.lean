import Wilansky.TopologyForAnalysis.Chapter03.Filters
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Zorn
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter
variable {X Y : Type*}

abbrev p056_l06 (X : Type*) := X → X → Prop
abbrev BinaryRelation := p056_l06

theorem p056_l08 (relation : BinaryRelation X) :
    ∃ graph : Set (X × X), ∀ x y, relation x y ↔ (x,y) ∈ graph :=
  ⟨{p | relation p.1 p.2},fun _ _ => Iff.rfl⟩
abbrev RelationAsPairs := @p056_l08

abbrev p056_l09 (X : Type*) := Preorder X
abbrev Poset := p056_l09

def p056_l09_reflexive (r : BinaryRelation X) := ∀ x, r x x
abbrev ReflexiveLaw := @p056_l09_reflexive
def p056_l10 (r : BinaryRelation X) := ∀ x y z, r x y → r y z → r x z
abbrev TransitiveLaw := @p056_l10
abbrev p056_l11 (r : BinaryRelation X) : BinaryRelation X := flip r
abbrev ReverseRelation := @p056_l11
def p056_l41 (r : BinaryRelation X) := ∀ x y, r x y → r y x → x = y
abbrev AntisymmetricLaw := @p056_l41

theorem orderLaws (X : Type*) [Preorder X] :
    ReflexiveLaw (X := X) (· ≥ ·) ∧ TransitiveLaw (X := X) (· ≥ ·) :=
  ⟨fun _ => le_rfl,fun _ _ _ first second => second.trans first⟩

theorem example_3_3_1_a : ReflexiveLaw (X := ℝ) (· ≥ ·) ∧ TransitiveLaw (X := ℝ) (· ≥ ·) :=
  orderLaws ℝ
abbrev RealOrderLaws := example_3_3_1_a
theorem example_3_3_1_b : ReflexiveLaw (X := ℕ+) (· ≥ ·) ∧ TransitiveLaw (X := ℕ+) (· ≥ ·) :=
  orderLaws ℕ+
abbrev PositiveOrderLaws := example_3_3_1_b

theorem example_3_3_2 (X : Type*) :
    ReflexiveLaw (X := Set X) (· ⊇ ·) ∧ TransitiveLaw (X := Set X) (· ⊇ ·) := orderLaws (Set X)
abbrev ContainmentOrder := example_3_3_2
theorem example_3_3_3 (X : Type*) :
    ReflexiveLaw (X := Set X) (· ⊆ ·) ∧ TransitiveLaw (X := Set X) (· ⊆ ·) := orderLaws (Set X)ᵒᵈ
abbrev InclusionOrder := example_3_3_3

def p056_l31 [Preorder X] (x y : X) := ¬ x ≤ y ∧ ¬ y ≤ x
abbrev IncomparablePair := @p056_l31
theorem p056_l33 : IncomparablePair (range ((↑) : ℚ → ℝ)) (Icc 0 1) := by
  obtain ⟨r,irrational,positive,below⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  exact ⟨fun inside => by
    have impossible : ((2 : ℚ) : ℝ) ∈ Icc 0 1 := inside ⟨2,rfl⟩
    norm_num at impossible,fun inside => irrational (inside ⟨positive.le,below.le⟩)⟩
abbrev RationalIntervalIncomparable := p056_l33

def PuncturedInterval := {x : ℝ // x ∈ Ioo (0 : ℝ) 2 ∧ x ≠ 1}
instance example_3_3_4_order : Preorder PuncturedInterval :=
  Preorder.lift fun x => OrderDual.toDual |x.val - 1|
abbrev ProximityToOneOrder := example_3_3_4_order

theorem example_3_3_4 :
    let a : PuncturedInterval := ⟨3/2,by norm_num⟩
    let b : PuncturedInterval := ⟨1/2,by norm_num⟩
    a ≥ b ∧ b ≥ a ∧ a ≠ b := by
  refine ⟨?_,?_,fun equal => ?_⟩
  · change |(3/2 : ℝ)-1| ≤ |1/2-1|; norm_num
  · change |(1/2 : ℝ)-1| ≤ |3/2-1|; norm_num
  · have : (3/2 : ℝ) = 1/2 := congrArg Subtype.val equal
    norm_num at this
abbrev EqualRadiiDifferentPoints := example_3_3_4

abbrev p056_l43 (X : Type*) [Preorder X] := IsDirectedOrder X
abbrev DirectedSet := p056_l43
theorem p056_l45_a : IsDirectedOrder ℝ ∧ IsDirectedOrder ℕ+ := ⟨inferInstance,inferInstance⟩
abbrev NumericDirectedOrders := p056_l45_a
theorem p056_l45_b (X : Type*) : IsDirectedOrder (Set X) ∧ IsDirectedOrder (Set X)ᵒᵈ :=
  ⟨inferInstance,inferInstance⟩
abbrev BothPowerSetDirections := p056_l45_b
theorem p056_l45_c : IsDirectedOrder PuncturedInterval := by
  constructor
  intro a b
  rcases le_total |a.val-1| |b.val-1| with first | second
  · exact ⟨a,le_rfl,first⟩
  · exact ⟨b,second,le_rfl⟩
abbrev ProximityOrderDirected := p056_l45_c

theorem example_3_3_5 {B : Set (Set X)} (base : IsFilterBase B) : IsDirectedOrder Bᵒᵈ := by
  constructor
  intro A C
  obtain ⟨E,member,inside⟩ := base.refines _ A.property _ C.property
  exact ⟨⟨E,member⟩,inside.trans inter_subset_left,inside.trans inter_subset_right⟩
abbrev FilterBaseDirectedByInclusion := @example_3_3_5

def problem_3_3_1_order (X : Type*) : Preorder X where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
abbrev DiscreteOrder := problem_3_3_1_order

theorem problem_3_3_1_corrected (X : Type*) :
    (letI := DiscreteOrder X; IsDirectedOrder X) ↔ Subsingleton X := by
  letI := DiscreteOrder X
  constructor
  · intro directed
    constructor
    intro x y
    obtain ⟨z,left,right⟩ := exists_ge_ge x y
    exact (show x = z from left).trans (show y = z from right).symm
  · intro unique
    exact ⟨fun x y => ⟨y,unique.allEq x y,rfl⟩⟩
abbrev DirectedDiscreteOrderCriterion := problem_3_3_1_corrected

theorem problem_3_3_1_counterexample :
    letI := DiscreteOrder Empty
    IsDirectedOrder Empty ∧ ¬ Nonempty Empty :=
  ⟨(problem_3_3_1_corrected _).2 inferInstance,fun ⟨x⟩ => nomatch x⟩
abbrev EmptyDiscreteOrderVacuouslyDirected := problem_3_3_1_counterexample

def problem_3_3_2_order (X : Type*) : Preorder X where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
abbrev IndiscreteOrder := problem_3_3_2_order

theorem problem_3_3_2 (X : Type*) : letI := IndiscreteOrder X; IsDirectedOrder X :=
  ⟨fun x _ => ⟨x,trivial,trivial⟩⟩
abbrev UniversalOrderDirected := problem_3_3_2

theorem problem_3_3_3_a (X : Type*) : AntisymmetricLaw (@Eq X) := fun _ _ equal _ => equal
abbrev DiscreteAntisymmetry := problem_3_3_3_a
-- The order is antisymmetric exactly when there is at most one point because of Errata Wilansky-009.
theorem problem_3_3_3_b_corrected (X : Type*) :
    AntisymmetricLaw (fun _ _ : X => True) ↔ Subsingleton X :=
  ⟨fun antisym => ⟨fun x y => antisym x y trivial trivial⟩,fun unique x y _ _ => unique.allEq x y⟩
abbrev UniversalAntisymmetryCriterion := problem_3_3_3_b_corrected
theorem problem_3_3_3_b_counterexample : AntisymmetricLaw (fun _ _ : Unit => True) :=
  (problem_3_3_3_b_corrected _).2 inferInstance
abbrev UniversalSingletonAntisymmetric := problem_3_3_3_b_counterexample

def p057_l17 (r : BinaryRelation X) := ∀ x y, r x y → r y x
abbrev SymmetricLaw := @p057_l17

def brother (parents : X → Set Y) (x y : X) := x ≠ y ∧ (parents x ∩ parents y).Nonempty

theorem problem_3_3_4_a (parents : X → Set Y) : SymmetricLaw (brother parents) :=
  fun _ _ h => ⟨Ne.symm h.1,by rw [inter_comm]; exact h.2⟩
abbrev BrotherRelationSymmetric := @problem_3_3_4_a

theorem problem_3_3_4_b [Nonempty X] (parents : X → Set Y) : ¬ ReflexiveLaw (brother parents) :=
  fun refl => (refl (Classical.choice inferInstance)).1 rfl
abbrev BrotherRelationNotReflexive := @problem_3_3_4_b

theorem problem_3_3_4_c (parents : X → Set Y)
    (siblings : ∃ x y, x ≠ y ∧ (parents x ∩ parents y).Nonempty) : ¬ TransitiveLaw (brother parents) := by
  obtain ⟨x,y,different,shared⟩ := siblings
  have reverse : (parents y ∩ parents x).Nonempty := by rwa [inter_comm]
  exact fun trans => (trans x y x ⟨different,shared⟩ ⟨different.symm,reverse⟩).1 rfl
abbrev BrotherRelationNotTransitive := @problem_3_3_4_c

theorem problem_3_3_5 (parents : X → Set Y) (female : X → Prop)
    (siblings : ∃ x y, female x ∧ ¬ female y ∧ (parents x ∩ parents y).Nonempty) :
    ¬ SymmetricLaw (fun x y => female x ∧ x ≠ y ∧ (parents x ∩ parents y).Nonempty) := by
  obtain ⟨x,y,sister,brother,shared⟩ := siblings
  exact fun symm => brother (symm x y ⟨sister,fun equal => brother (equal ▸ sister),shared⟩).1
abbrev SisterRelationOnNurses := @problem_3_3_5

theorem problem_3_3_6 [Preorder X] [IsDirectedOrder X] {S : Set X} (finite : S.Finite)
    (inhabited : S.Nonempty) : BddAbove S := by
  obtain ⟨x,_⟩ := inhabited
  letI : Nonempty X := ⟨x⟩
  exact finite.bddAbove
abbrev FiniteDirectedBound := @problem_3_3_6

abbrev p057_l25 (r : BinaryRelation X) := Equivalence r
abbrev EquivalenceRelation := @p057_l25

theorem problem_3_3_7 {r : BinaryRelation X} (law : Equivalence r) :
    ∃! partition : Set (Set X), ⋃₀ partition = univ ∧
      partition.PairwiseDisjoint id ∧ ∀ A ∈ partition, ∃ y, A = {x | r x y} := by
  let block := fun y => {x | r x y}
  have same {x y : X} (related : r x y) : block x = block y :=
    Set.ext fun _ => ⟨fun h => law.trans h related,fun h => law.trans h (law.symm related)⟩
  refine ⟨range block,⟨eq_univ_of_forall (fun x => ⟨_,⟨x,rfl⟩,law.refl x⟩),?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ different
    exact disjoint_left.2 fun _ left right => different (same (law.trans (law.symm left) right))
  · rintro _ ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro family ⟨covers,_,classes⟩
    apply Subset.antisymm
    · intro A member
      obtain ⟨y,equal⟩ := classes A member
      exact ⟨y,equal.symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨A,member,inside⟩ := (show x ∈ ⋃₀ family by rw [covers]; trivial)
      obtain ⟨y,rfl⟩ := classes _ member
      rw [same (show r x y from inside)]
      exact member
abbrev UniqueEquivalenceClassPartition := @problem_3_3_7

theorem problem_3_3_101 : ∃ r : BinaryRelation Bool, SymmetricLaw r ∧ TransitiveLaw r ∧ ¬ ReflexiveLaw r :=
  ⟨fun x y => x = true ∧ y = true,fun _ _ h => h.symm,fun _ _ _ h k => ⟨h.1,k.2⟩,
    fun refl => Bool.noConfusion (refl false).1⟩
abbrev PartialEquivalenceWithoutReflexivity := problem_3_3_101

theorem problem_3_3_101_hint {r : BinaryRelation X} (symmetric : SymmetricLaw r)
    (transitive : TransitiveLaw r) {x y : X} (related : r x y) : r x x :=
  transitive _ _ _ related (symmetric _ _ related)
abbrev PartialEquivalenceReflexiveOnSupport := @problem_3_3_101_hint

theorem problem_3_3_102_a [Preorder X] [Preorder Y] (p q : X × Y) :
    (p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧
      ReflexiveLaw (X := X × Y) (· ≥ ·) ∧ TransitiveLaw (X := X × Y) (· ≥ ·) :=
  ⟨Iff.rfl,orderLaws _⟩
abbrev CoordinatePreorder := @problem_3_3_102_a
theorem problem_3_3_102_b [Preorder X] [Preorder Y] [IsDirectedOrder X] [IsDirectedOrder Y] :
    IsDirectedOrder (X × Y) := by
  constructor
  intro p q
  obtain ⟨a,left,right⟩ := exists_ge_ge p.1 q.1
  obtain ⟨b,lower,upper⟩ := exists_ge_ge p.2 q.2
  exact ⟨(a,b),⟨left,lower⟩,right,upper⟩
abbrev ProductDirected := @problem_3_3_102_b
theorem problem_3_3_103 : Ici ((0,0) : ℝ × ℝ) = Ici 0 ×ˢ Ici 0 := rfl
abbrev ClosedFirstQuadrant := problem_3_3_103

def p058_l61 (U V : BinaryRelation X) : BinaryRelation X := fun x y => ∃ a, U a y ∧ V x a
abbrev RelationCompose := @p058_l61

theorem problem_3_3_204_a (U : BinaryRelation X) :
    TransitiveLaw U ↔ ∀ x y, RelationCompose U U x y → U x y :=
  ⟨fun trans x y ⟨z,right,left⟩ => trans x z y left right,
    fun included x y z left right => included x z ⟨y,right,left⟩⟩
abbrev TransitiveCompositionTest := @problem_3_3_204_a

theorem problem_3_3_204_b : ∃ U : BinaryRelation ℕ, TransitiveLaw U ∧ RelationCompose U U ≠ U := by
  refine ⟨(· < ·),fun _ _ _ => lt_trans,fun equal => ?_⟩
  obtain ⟨n,upper,lower⟩ := (show RelationCompose (· < ·) (· < ·) (0 : ℕ) 1 by rw [equal]; decide)
  omega
abbrev StrictOrderSquareProper := problem_3_3_204_b

theorem problem_3_3_205 {U V : BinaryRelation X} (first : Equivalence U) (second : Equivalence V) :
    Equivalence (RelationCompose U V) ↔ RelationCompose U V = RelationCompose V U := by
  constructor
  · intro composite
    funext x y
    apply propext
    constructor
    · intro related
      obtain ⟨a,u,v⟩ := composite.symm related
      exact ⟨a,second.symm v,first.symm u⟩
    · rintro ⟨a,v,u⟩
      exact composite.symm ⟨a,first.symm u,second.symm v⟩
  · intro commute
    refine ⟨fun x => ⟨x,first.refl x,second.refl x⟩,?_,?_⟩
    · rintro x y ⟨a,u,v⟩
      rw [commute]; exact ⟨a,second.symm v,first.symm u⟩
    · rintro x y z ⟨a,u,v⟩ ⟨b,w,t⟩
      obtain ⟨c,right,left⟩ := (show RelationCompose U V a b by rw [commute]; exact ⟨y,t,u⟩)
      exact ⟨c,first.trans right w,second.trans v left⟩
abbrev CommutingEquivalenceRelations := @problem_3_3_205

end Wilansky.TopologyForAnalysis.Chapter03
