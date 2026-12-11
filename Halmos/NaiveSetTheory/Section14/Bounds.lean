import Halmos.NaiveSetTheory.Section14.Orders
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-! Extrema and bounds, including the source's concrete example exercises. -/
namespace Halmos.NaiveSetTheory.Section14
universe u
variable {α : Type u} [PartialOrder α]

abbrev prose_candidate_P064L033 (a : α) := IsLeast Set.univ a
abbrev LeastElement := @prose_candidate_P064L033
theorem prose_candidate_P064L034 {a b : α} (ha : LeastElement a) (hb : LeastElement b) : a = b := ha.unique hb
abbrev LeastElementUnique := @prose_candidate_P064L034
abbrev definition_P064L036 (a : α) := IsGreatest Set.univ a
abbrev GreatestElement := @definition_P064L036
theorem theorem_P064L037 {a b : α} (ha : GreatestElement a) (hb : GreatestElement b) : a = b := ha.unique hb
abbrev GreatestElementUnique := @theorem_P064L037
theorem theorem_P064L038 : IsLeast (Set.univ : Set ℕ) 0 ∧ ¬ ∃ n, IsGreatest (Set.univ : Set ℕ) n := by
  refine ⟨⟨Set.mem_univ _, fun _ _ => Nat.zero_le _⟩, ?_⟩
  rintro ⟨n,hn⟩
  have := hn.2 (Set.mem_univ (n+1))
  omega
abbrev NaturalsLeastZeroNoGreatest := theorem_P064L038
theorem theorem_P064L039 : IsGreatest (Set.univ : Set ℕᵒᵈ) 0 ∧ ¬ ∃ n, IsLeast (Set.univ : Set ℕᵒᵈ) n :=
  theorem_P064L038
abbrev ReverseNaturalsGreatestZeroNoLeast := theorem_P064L039
abbrev prose_candidate_P064L042 (a : α) := IsMin a
abbrev MinimalElement := @prose_candidate_P064L042
theorem MinimalElementBridge (a : α) : MinimalElement a ↔ ∀ x, ¬ x < a := isMin_iff_forall_not_lt
theorem prose_candidate_P064L043 (a : α) : MinimalElement a ↔ ∀ x, x ≤ a → x = a := by
  constructor
  · intro h x hx; exact le_antisymm hx (h hx)
  · intro h x hx; exact (h x hx).ge
abbrev MinimalIffWeakPredecessorsEqual := @prose_candidate_P064L043

omit [PartialOrder α] in
theorem theorem_P065L007 (X : Set α) {x : α} (hx : x ∈ X) :
    Minimal (fun E : Set α => E ⊆ X ∧ E.Nonempty) {x} := by
  refine ⟨⟨Set.singleton_subset_iff.mpr hx, Set.singleton_nonempty x⟩, ?_⟩
  intro E hE hsub
  exact (hE.2.subset_singleton_iff.mp hsub).symm.subset
abbrev SingletonMinimalNonemptySubsets := @theorem_P065L007
omit [PartialOrder α] in
theorem theorem_P065L008 (X : Set α) :
    (∃ E, IsLeast {E : Set α | E ⊆ X ∧ E.Nonempty} E) ↔ ∃ x, X = {x} := by
  constructor
  · rintro ⟨E,hE⟩
    obtain ⟨x,hx⟩ := hE.1.2
    refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (hE.1.1 hx))⟩
    intro y hy
    have hxy : x ∈ ({y} : Set α) := hE.2 ⟨Set.singleton_subset_iff.mpr hy, Set.singleton_nonempty y⟩ hx
    simpa only [Set.mem_singleton_iff, eq_comm] using hxy
  · rintro ⟨x,rfl⟩
    refine ⟨{x}, ⟨⟨Set.Subset.rfl, Set.singleton_nonempty x⟩, ?_⟩⟩
    intro E hE
    exact (hE.2.subset_singleton_iff.mp hE.1).symm.subset
abbrev NonemptySubsetsLeastIffSingleton := @theorem_P065L008
abbrev definition_P065L010 (a : α) := IsMax a
abbrev MaximalElement := @definition_P065L010
theorem MaximalElementBridge (a : α) : MaximalElement a ↔ ∀ x, ¬ a < x := isMax_iff_forall_not_lt
theorem prose_candidate_P065L011 (a : α) : MaximalElement a ↔ ∀ x, a ≤ x → x = a := by
  constructor
  · intro h x hx; exact le_antisymm (h hx) hx
  · intro h x hx; exact (h x hx).le
abbrev MaximalIffWeakSuccessorsEqual := @prose_candidate_P065L011
abbrev definition_P065L012 (E : Set α) (a : α) := a ∈ lowerBounds E
abbrev LowerBound := @definition_P065L012
abbrev definition_P065L013 (E : Set α) (a : α) := a ∈ upperBounds E
abbrev UpperBound := @definition_P065L013

theorem exercise_P065L016 :
    (lowerBounds (Set.univ : Set ℤ) = ∅ ∧ upperBounds (Set.univ : Set ℤ) = ∅) ∧
    ((-1 : ℤ) ∈ lowerBounds {0} ∧ (0 : ℤ) ∈ lowerBounds {0} ∧
      (0 : ℤ) ∈ upperBounds {0} ∧ (1 : ℤ) ∈ upperBounds {0}) ∧
    (lowerBounds (Set.Ioo (0 : ℚ) 1) = Set.Iic 0 ∧
      upperBounds (Set.Ioo (0 : ℚ) 1) = Set.Ici 1 ∧
      Disjoint (lowerBounds (Set.Ioo (0 : ℚ) 1)) (Set.Ioo 0 1) ∧
      Disjoint (upperBounds (Set.Ioo (0 : ℚ) 1)) (Set.Ioo 0 1)) := by
  refine ⟨⟨NoBotOrder.lowerBounds_univ, NoTopOrder.upperBounds_univ⟩, by norm_num, ?_⟩
  have hlo := lowerBounds_Ioo (show (0 : ℚ) < 1 by norm_num)
  have hup := upperBounds_Ioo (show (0 : ℚ) < 1 by norm_num)
  refine ⟨hlo,hup,?_,?_⟩
  · rw [hlo]; exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx) hy.1
  · rw [hup]; exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx) hy.2
abbrev OrderBoundExamplesQuery := exercise_P065L016
abbrev definition_P065L016O02 (E : Set α) := lowerBounds E
abbrev LowerBounds := @definition_P065L016O02
abbrev definition_P065L017 (E : Set α) := upperBounds E
abbrev UpperBounds := @definition_P065L017
theorem theorem_P065L019 (E : Set α) (h : (lowerBounds E ∩ E).Nonempty) :
    ∃ a, IsLeast E a ∧ lowerBounds E ∩ E = {a} := by
  obtain ⟨a,ha,hEa⟩ := h
  refine ⟨a,⟨hEa,ha⟩,Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨hx,hEx⟩; exact Set.mem_singleton_iff.mpr (le_antisymm (hx hEa) (ha hEx))
  · intro hx; rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨ha,hEa⟩
abbrev LowerBoundsMeetingSubset := @theorem_P065L019
theorem theorem_P065L020 (E : Set α) (h : (upperBounds E ∩ E).Nonempty) :
    ∃ a, IsGreatest E a ∧ upperBounds E ∩ E = {a} :=
  @theorem_P065L019 αᵒᵈ _ E h
abbrev UpperBoundsMeetingSubset := @theorem_P065L020
abbrev definition_P065L021 (E : Set α) (a : α) := IsGLB E a
abbrev Infimum := @definition_P065L021
theorem theorem_P065L025 (E : Set α) {a b : α} (ha : IsGLB E a) (hb : IsGLB E b) : a = b := ha.unique hb
abbrev InfimumUnique := @theorem_P065L025
abbrev definition_P065L027 (E : Set α) (a : α) := IsLUB E a
abbrev Supremum := @definition_P065L027
theorem prose_candidate_P065L028 (E : Set α) {a b : α} (ha : IsLUB E a) (hb : IsLUB E b) : a = b := ha.unique hb
abbrev SupremumUnique := @prose_candidate_P065L028
theorem exercise_P065L030 :
    IsGLB (Set.Ioo (0 : ℚ) 1) 0 ∧ IsLUB (Set.Ioo (0 : ℚ) 1) 1 ∧
      ¬ (0 : ℚ) ∈ Set.Ioo 0 1 ∧ ¬ (1 : ℚ) ∈ Set.Ioo 0 1 := by
  have hlo := lowerBounds_Ioo (show (0 : ℚ) < 1 by norm_num)
  have hup := upperBounds_Ioo (show (0 : ℚ) < 1 by norm_num)
  refine ⟨?_,?_,by simp,by simp⟩
  · change IsGreatest (lowerBounds _) _
    rw [hlo]
    exact ⟨by simp,fun _ h => h⟩
  · change IsLeast (upperBounds _) _
    rw [hup]
    exact ⟨by simp,fun _ h => h⟩
abbrev PosetExamplesQuery := exercise_P065L030

end Halmos.NaiveSetTheory.Section14
