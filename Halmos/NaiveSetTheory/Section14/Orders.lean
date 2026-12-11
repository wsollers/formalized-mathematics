import Halmos.NaiveSetTheory.Section13.Finite
import Mathlib.Data.PFun
import Mathlib.Order.Category.PartOrd
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Cover
import Mathlib.Order.Minimal

/-! Partial orders and their strict parts in Mathlib's typed vocabulary. -/
namespace Halmos.NaiveSetTheory.Section14
universe u v
variable {α : Type u} {β : Type v}

abbrev prose_candidate_P062L012 (R : α → α → Prop) := Std.Antisymm R
abbrev AntisymmetricRelation := @prose_candidate_P062L012
abbrev definition_P062L014 (α : Type u) := _root_.PartialOrder α
abbrev PartialOrder := definition_P062L014
theorem PartialOrderBridge (R : α → α → Prop) : IsPartialOrder α R ↔
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧
      (∀ x y z, R x y → R y z → R x z) := by
  constructor
  · intro h; exact ⟨h.refl, h.antisymm, h.trans⟩
  · rintro ⟨hr, ha, ht⟩; exact { refl := hr, antisymm := ha, trans := ht }
abbrev prose_candidate_P062L021 (α : Type u) := LinearOrder α
abbrev TotalOrder := prose_candidate_P062L021
abbrev prose_candidate_P062L022 := LinOrd
abbrev ChainTerminology := prose_candidate_P062L022

theorem exercise_P062L023 (R : SetRel α α) :
    Std.Antisymm (fun x y => (x, y) ∈ R) ↔ (R ∩ SetRel.inv R) \ SetRel.id = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ ⟨⟨hxy, hyx⟩, hn⟩
    exact hn (h.antisymm x y hxy hyx)
  · intro h
    refine ⟨fun x y hxy hyx => ?_⟩
    by_contra hn
    have : (x,y) ∈ (R ∩ SetRel.inv R) \ SetRel.id := ⟨⟨hxy,hyx⟩,hn⟩
    simp [h] at this
abbrev AntisymmetryConverseEquation := @exercise_P062L023
theorem exercise_P062L023O02 (R : SetRel α α) :
    Std.Total (fun x y => (x,y) ∈ R) ↔ R ∪ SetRel.inv R = Set.univ := by
  constructor
  · intro h; exact Set.eq_univ_of_forall fun p => h.total p.1 p.2
  · intro h
    exact ⟨fun x y => show (x,y) ∈ R ∪ SetRel.inv R from h.symm ▸ Set.mem_univ _⟩
abbrev TotalityConverseEquation := @exercise_P062L023O02
theorem theorem_P062L026 (X : Set α) : IsPartialOrder {E : Set α // E ⊆ X} (· ≤ ·) := inferInstance
abbrev InclusionOrdersPowerSet := @theorem_P062L026
theorem prose_candidate_P062L027 (X : Set α) :
    (∀ E F : Set α, E ⊆ X → F ⊆ X → E ⊆ F ∨ F ⊆ E) ↔ X = ∅ ∨ ∃ x, X = {x} := by
  constructor
  · intro h
    rcases X.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact Or.inl he
    · right
      refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx)⟩
      intro y hy
      rcases h {y} {x} (Set.singleton_subset_iff.mpr hy) (Set.singleton_subset_iff.mpr hx) with h | h
      · exact h (Set.mem_singleton y)
      · have := h (Set.mem_singleton x); simpa only [Set.mem_singleton_iff, eq_comm] using this
  · rintro (rfl | ⟨x,rfl⟩) E F hE hF
    · exact Or.inl (Set.eq_empty_of_subset_empty hE ▸ Set.empty_subset _)
    · rcases Set.subset_singleton_iff_eq.mp hE with rfl | rfl
      · exact Or.inl (Set.empty_subset _)
      · exact Or.inr hF
abbrev PowerSetInclusionTotalIff := @prose_candidate_P062L027
theorem theorem_P063L007 : IsLinearOrder ℕ (· ≤ ·) := inferInstance
abbrev NaturalOrderIsTotal := theorem_P063L007

abbrev definition_P063L010 (α : Type u) (β : Type v) := PFun α β
abbrev PartialFunctions := definition_P063L010
theorem PartialFunctionsGraphBridge (R : Set (α × β)) :
    (∃ f : PFun α β, f.graph = R) ↔
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z := by
  classical
  constructor
  · rintro ⟨f,rfl⟩ x y z hy hz; exact Part.mem_unique hy hz
  · intro h
    let f : PFun α β := fun x => ⟨∃ y, (x,y) ∈ R, fun hx => Classical.choose hx⟩
    refine ⟨f, ?_⟩
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,he⟩
      change Classical.choose hx = y at he
      rw [← he]
      exact Classical.choose_spec hx
    · intro hxy
      refine ⟨⟨y,hxy⟩, ?_⟩
      change Classical.choose (show ∃ z, (x,z) ∈ R from ⟨y,hxy⟩) = y
      exact h x _ y (Classical.choose_spec (show ∃ z, (x,z) ∈ R from ⟨y,hxy⟩)) hxy
abbrev definition_P063L012 (f g : PFun α β) := @LE.le (α → Part β) inferInstance f g
abbrev FunctionExtensionOrder := @definition_P063L012
theorem FunctionExtensionBridge (f g : PFun α β) : FunctionExtensionOrder f g ↔
    ∀ x (hx : (f x).Dom), ∃ hg : (g x).Dom, (f x).get hx = (g x).get hg := by
  constructor
  · intro h x hx
    obtain ⟨hg,he⟩ := h x ((f x).get hx) ⟨hx,rfl⟩
    exact ⟨hg,he.symm⟩
  · intro h x y hy
    obtain ⟨hx,rfl⟩ := hy
    obtain ⟨hg,he⟩ := h x hx
    exact ⟨hg,he.symm⟩
theorem theorem_P063L016 (f g : PFun α β) : FunctionExtensionOrder f g ↔ f.graph ⊆ g.graph := by
  constructor
  · intro h p hp; exact h p.1 p.2 hp
  · intro h x y hy; exact h (show (x,y) ∈ f.graph from hy)
abbrev FunctionExtensionIffInclusion := @theorem_P063L016
theorem theorem_P063L016O02 : IsPartialOrder (PFun α β) FunctionExtensionOrder :=
  inferInstanceAs (IsPartialOrder (α → Part β) (· ≤ ·))
abbrev FunctionExtensionIsPartialOrder := @theorem_P063L016O02
abbrev definition_P063L018 := PartOrd
abbrev PartiallyOrderedSet := definition_P063L018
theorem prose_candidate_P063L021 [PartialOrder α] :
    SetRel.dom ({p : α × α | p.1 ≤ p.2} : SetRel α α) = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨x,le_rfl⟩
abbrev PartialOrderRecoversCarrier := @prose_candidate_P063L021
abbrev definition_P063L027 := LinOrd
abbrev TotallyOrderedSet := definition_P063L027
abbrev prose_candidate_P063L031 [PartialOrder α] : α → α → Prop := (· ≥ ·)
abbrev ReverseOrderNotation := @prose_candidate_P063L031
abbrev prose_candidate_P063L033 [PartialOrder α] : α → α → Prop := (· < ·)
abbrev StrictOrderPart := @prose_candidate_P063L033
theorem StrictOrderPartBridge [PartialOrder α] (x y : α) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne
theorem theorem_P063L035 [PartialOrder α] {x y : α} (h : x < y) : ¬ y < x := not_lt_of_gt h
abbrev StrictOrderAsymmetric := @theorem_P063L035
theorem theorem_P064L009 [PartialOrder α] {x y z : α} (h : x < y) (h' : y < z) : x < z := lt_trans h h'
abbrev StrictOrderTransitive := @theorem_P064L009
theorem prose_candidate_P064L011 (S : α → α → Prop) (ha : Std.Asymm S) (ht : IsTrans α S) :
    IsPartialOrder α (Relation.ReflGen S) := by
  apply (PartialOrderBridge _).mpr
  simp only [Relation.reflGen_iff]
  refine ⟨fun x => Or.inl True.intro, ?_, ?_⟩
  · intro x y hxy hyx
    rcases hxy with rfl | hxy
    · rfl
    rcases hyx with he | hyx
    · exact he
    · exact (ha.asymm x y hxy hyx).elim
  · intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (ht.trans x y z hxy hyz)
abbrev AsymmetricTransitiveGivesPartialOrder := @prose_candidate_P064L011
abbrev definition_P064L013 (R : SetRel α α) := R \ SetRel.id
abbrev StrictRelation := @definition_P064L013
abbrev definition_P064L015 (S : α → α → Prop) := Relation.ReflGen S
abbrev WeakRelation := @definition_P064L015
theorem WeakRelationBridge (S : α → α → Prop) (x y : α) : WeakRelation S x y ↔ S x y ∨ x = y := by
  change Relation.ReflGen S x y ↔ _
  simp [Relation.reflGen_iff, or_comm, eq_comm]
def definition_P064L018 (R : α → α → Prop) := IsPartialOrder α R ∨ IsPartialOrder α (Relation.ReflGen R)
abbrev PartiallyOrders := @definition_P064L018
abbrev definition_P064L020 [PartialOrder α] (a : α) := Set.Iio a
abbrev StrictInitialSegment := @definition_P064L020
abbrev definition_P064L022 [PartialOrder α] (a : α) := Set.Iic a
abbrev WeakInitialSegment := @definition_P064L022
abbrev definition_P064L028 [PartialOrder α] (x y z : α) := y ∈ Set.Icc x z
abbrev Between := @definition_P064L028
abbrev definition_P064L029 [PartialOrder α] (x y z : α) := y ∈ Set.Ioo x z
abbrev StrictlyBetween := @definition_P064L029
abbrev definition_P064L030 [PartialOrder α] (x y : α) := CovBy x y
abbrev ImmediatePredecessor := @definition_P064L030

end Halmos.NaiveSetTheory.Section14
