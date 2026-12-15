import Zoerich.MathematicalAnalysis1.Chapter01.Composition
import Mathlib.Data.Rel
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Choose
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! §1.3.4 and Exercises 1–2. `SetRel.comp` lists the earlier relation first. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open Set Function

variable {X Y Z : Type*}

abbrev definition_1_3_1 (A B : Type*) := SetRel A B

abbrev p041_l16 (R : SetRel X Y) := (R.dom, R.cod)

theorem p041_l19 (R : SetRel X Y) (A : Set X) (B : Set Y) :
    R ⊆ A ×ˢ B ↔ R.dom ⊆ A ∧ R.cod ⊆ B := by
  constructor
  · intro h
    exact ⟨fun x ⟨y,e⟩ => (h (show (x,y) ∈ R from e)).1,
      fun y ⟨x,e⟩ => (h (show (x,y) ∈ R from e)).2⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ h
    exact ⟨a ⟨y,h⟩, b ⟨x,h⟩⟩

theorem example_1_3_13 (x y : X) : (x,y) ∈ diagonal X ↔ x = y := Iff.rfl

theorem example_1_3_14 :
    Equivalence (fun a b : AffineSubspace ℝ (ℝ × ℝ) => AffineSubspace.Parallel a b) :=
  AffineSubspace.Parallel.equivalence

abbrev p042_l06 (r : X → X → Prop) := Equivalence r

def p042_l38 (R : SetRel X X) := R.dom = R.cod ∧ ∀ x ∈ R.dom, (x,x) ∈ R

theorem p042_l38_ambient (R : SetRel X X) :
    (∀ x : X, (x,x) ∈ R) ↔ p042_l38 R ∧ R.dom = univ := by
  constructor
  · intro h
    have a : R.dom = univ := eq_univ_of_forall fun x => ⟨x,h x⟩
    have b : R.cod = univ := eq_univ_of_forall fun x => ⟨x,h x⟩
    exact ⟨⟨a.trans b.symm,fun x _ => h x⟩,a⟩
  · rintro ⟨r,d⟩ x
    exact r.2 x (by rw [d]; trivial)

theorem example_1_3_15 (A B C : Set X) :
    (A ⊆ B ∨ B ⊆ A ∨ (¬ A ⊆ B) ∧ ¬ B ⊆ A) ∧
    A ⊆ A ∧ (A ⊆ B → B ⊆ C → A ⊆ C) ∧ (A ⊆ B → B ⊆ A → A = B) :=
  ⟨by tauto, Subset.rfl, fun a b => a.trans b, fun a b => a.antisymm b⟩

abbrev p042_l22 (r : X → X → Prop) := IsPartialOrder X r

theorem p042_l25 (r : X → X → Prop) :
    IsLinearOrder X r ↔
    (∀ a b c, r a b → r b c → r a c) ∧ (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a) := by
  constructor
  · intro h
    exact ⟨h.trans,h.antisymm,h.total⟩
  · rintro ⟨t,a,c⟩
    exact { refl := fun x => (c x x).elim id id, trans := t, antisymm := a, total := c }

theorem p042_l33 (a b : ℝ) : a ≤ b ∨ b ≤ a := le_total a b

def p042_l36 (R : SetRel X Y) := ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z

theorem p043_l04 (R : SetRel X Y) :
    p042_l36 R ↔ ∃! f : R.dom → Y, ∀ x : R.dom, ∀ y, (x.val,y) ∈ R ↔ f x = y := by
  constructor
  · intro sv
    have e (x : R.dom) : ∃ y, (x.val,y) ∈ R := x.property
    choose f hf using e
    refine ⟨f,fun x y => ⟨sv _ _ _ (hf x),fun h => h ▸ hf x⟩,fun g hg => ?_⟩
    exact funext fun x => (hg x _).mp (hf x)
  · rintro ⟨f,h,_⟩ x y z a b
    let u : R.dom := ⟨x,y,a⟩
    exact ((h u y).mp a).symm.trans ((h u z).mp b)

theorem p043_l05 (R : SetRel X Y) :
    (∀ x, ∃! y, (x,y) ∈ R) ↔ p042_l36 R ∧ R.dom = univ := by
  constructor
  · intro h
    exact ⟨fun x _ _ => (h x).unique, eq_univ_of_forall fun x => (h x).exists⟩
  · rintro ⟨h,d⟩ x
    have hx : x ∈ R.dom := d.symm ▸ mem_univ x
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,hy,fun z hz => h x z y hz hy⟩

theorem p043_l20 (f : X → Y) (x : X) (y : Y) : (x,y) ∈ graph f ↔ y = f x := eq_comm

theorem p043_l28 (R : SetRel X Y) :
    (∃! f, graph f = R) ↔ p042_l36 R ∧ R.dom = univ :=
  (SetRel.exists_graph_eq_iff R).trans (p043_l05 R)

theorem p043_l47 (R : SetRel X Y) (S : SetRel Y Z) (x : X) (z : Z) :
    (x,z) ∈ R.comp S ↔ ∃ y, (x,y) ∈ R ∧ (y,z) ∈ S := Iff.rfl

theorem exercise_1_3_1_a (R : SetRel X Y) (S : SetRel Y X)
    (h : R.comp S = diagonal X) (k : S.comp R = diagonal Y) :
    ∃ e : X ≃ Y, graph e = R ∧ graph e.symm = S := by
  have hx (x : X) : ∃ y, (x,y) ∈ R ∧ (y,x) ∈ S :=
    show (x,x) ∈ R.comp S by rw [h]; exact rfl
  have hy (y : Y) : ∃ x, (y,x) ∈ S ∧ (x,y) ∈ R :=
    show (y,y) ∈ S.comp R by rw [k]; exact rfl
  choose f hf using hx
  choose g hg using hy
  have dx (x z : X) (y : Y) (a : (x,y) ∈ R) (b : (y,z) ∈ S) : x = z := by
    have e : (x,z) ∈ R.comp S := ⟨y,a,b⟩
    rw [h] at e
    exact e
  have dy (y z : Y) (x : X) (a : (y,x) ∈ S) (b : (x,z) ∈ R) : y = z := by
    have e : (y,z) ∈ S.comp R := ⟨x,a,b⟩
    rw [k] at e
    exact e
  refine ⟨⟨f,g,fun x => dx _ _ _ (hg (f x)).2 (hf x).2,
    fun y => dy _ _ _ (hf (g y)).2 (hg y).2⟩, ?_, ?_⟩
  · ext ⟨x,y⟩
    change f x = y ↔ _
    exact ⟨by rintro rfl; exact (hf x).1, fun a => dy _ _ _ (hf x).2 a⟩
  · ext ⟨y,x⟩
    change g y = x ↔ _
    exact ⟨by rintro rfl; exact (hg y).1, fun a => dx _ _ _ (hg y).2 a⟩

theorem exercise_1_3_1_b (R : SetRel X X) : R.IsTrans ↔ R.comp R ⊆ R :=
  SetRel.isTrans_iff_comp_subset_self

abbrev p044_l16 (R : SetRel X Y) := R.inv

theorem exercise_1_3_1_c (R : SetRel X X) :
    (∀ x y, (x,y) ∈ R → (y,x) ∈ R → x = y) ↔ R ∩ R.inv ⊆ diagonal X :=
  ⟨fun h ⟨x,y⟩ e => h x y e.1 e.2, fun h x y a b => @h (x,y) ⟨a,b⟩⟩

theorem exercise_1_3_1_d (R : SetRel X X) :
    (∀ x y, (x,y) ∈ R ∨ (y,x) ∈ R) ↔ R ∪ R.inv = univ :=
  ⟨fun h => eq_univ_of_forall fun p => h p.1 p.2,
    fun h x y => show (x,y) ∈ R ∪ R.inv by rw [h]; trivial⟩

abbrev p044_l21 (f : X → Y) (y : Y) := f ⁻¹' {y}

theorem exercise_1_3_2_a (X Y : Type*) :
    (∀ x : X, p044_l21 (@Prod.fst X Y) x = {x} ×ˢ univ) ∧
    (∀ y : Y, p044_l21 (@Prod.snd X Y) y = univ ×ˢ {y}) := by
  constructor <;> intro z <;> ext <;> simp [p044_l21]

theorem exercise_1_3_2_b (f : X → Y) : Equivalence (fun x y => f x = f y) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem exercise_1_3_2_c (f : X → Y) :
    Pairwise (fun y z => Disjoint (p044_l21 f y) (p044_l21 f z)) ∧
    (⋃ y, p044_l21 f y) = univ := by
  constructor
  · intro y z h
    exact disjoint_left.mpr fun x (a : f x = y) (b : f x = z) => h (a.symm.trans b)
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x,rfl⟩

theorem exercise_1_3_2_d (r : X → X → Prop) (h : Equivalence r) :
    let C := fun x => {y | r x y}
    (⋃ x, C x) = univ ∧ ∀ x y, C x = C y ∨ Disjoint (C x) (C y) := by
  intro C
  refine ⟨eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,h.refl x⟩, fun x y => ?_⟩
  by_cases e : r x y
  · exact .inl (Set.ext fun _ => ⟨h.trans (h.symm e), h.trans e⟩)
  · exact .inr (disjoint_left.mpr fun _ a b => e (h.trans a (h.symm b)))

abbrev BinaryRelation := @definition_1_3_1
abbrev RelationProjections := @p041_l16
abbrev RelationCarriers := @p041_l19
abbrev DiagonalEquality := @example_1_3_13
abbrev ParallelLines := @example_1_3_14
abbrev EquivalenceRelation := @p042_l06
abbrev OccupiedReflexivity := @p042_l38
abbrev ReflexiveOnOccupiedCarrier := @p042_l38_ambient
abbrev InclusionOrder := @example_1_3_15
abbrev PartialOrdering := @p042_l22
abbrev TotalOrdering := @p042_l25
abbrev ComparableReals := @p042_l33
abbrev SingleValued := @p042_l36
abbrev FunctionOnActualDomain := @p043_l04
abbrev EverywhereFunctional := @p043_l05
abbrev GraphMembership := @p043_l20
abbrev GraphCorrespondence := @p043_l28
abbrev RelationalComposite := @p043_l47
abbrev InverseRelations := @exercise_1_3_1_a
abbrev TransitivityTest := @exercise_1_3_1_b
abbrev RelationTranspose := @p044_l16
abbrev AntisymmetryTest := @exercise_1_3_1_c
abbrev ComparabilityTest := @exercise_1_3_1_d
abbrev Fiber := @p044_l21
abbrev ProjectionFibers := @exercise_1_3_2_a
abbrev SameFiberEquivalence := @exercise_1_3_2_b
abbrev FiberPartition := @exercise_1_3_2_c
abbrev EquivalenceClasses := @exercise_1_3_2_d

end Zoerich.MathematicalAnalysis1.Chapter01
