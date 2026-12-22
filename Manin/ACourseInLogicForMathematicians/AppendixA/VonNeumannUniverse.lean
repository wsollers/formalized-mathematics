import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Order.WellFounded

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.AppendixA

open ZFSet
universe u

theorem item_A_6 (x : ZFSet) : x.IsOrdinal ↔ x.IsTransitive ∧ IsWellOrder _ (Subrel (· ∈ ·) (· ∈ x)) :=
  isOrdinal_iff_isWellOrder
abbrev OrdinalSets := @item_A_6

theorem item_A_7_a : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) ∧
    ∀ a b : Ordinal.{u}, a.toZFSet ∈ b.toZFSet ↔ a < b :=
  ⟨Ordinal.lt_wf, fun _ _ => Ordinal.toZFSet_mem_toZFSet_iff⟩
abbrev OrdinalMembershipOrder := @item_A_7_a

theorem item_A_8_a (n : ℕ) : Ordinal.toZFSet.{u} 0 = ∅ ∧
    Ordinal.toZFSet.{u} (n+1 : ℕ) = insert (Ordinal.toZFSet n) (Ordinal.toZFSet n) := by
  rw [Nat.cast_add_one]
  exact ⟨Ordinal.toZFSet_zero, Ordinal.toZFSet_add_one _⟩
abbrev FiniteOrdinalRecursion := @item_A_8_a

def item_A_12 (x : ZFSet) := ∃ a, x ∈ vonNeumann a
abbrev InUniverse := @item_A_12

theorem item_A_12_stages (a : Ordinal.{u}) : vonNeumann.{u} 0 = ∅ ∧ vonNeumann (a+1) = (vonNeumann a).powerset ∧
    (Order.IsSuccLimit a → vonNeumann a = ⋃ i : Set.Iio a, vonNeumann i) :=
  ⟨vonNeumann_zero, vonNeumann_add_one _, fun h => vonNeumann_of_isSuccPrelimit h.isSuccPrelimit⟩
abbrev HierarchyRecursion := @item_A_12_stages

theorem item_A_13 (a : Ordinal) : (vonNeumann a).IsTransitive := isTransitive_vonNeumann a
abbrev StageTransitivity := @item_A_13

theorem p108_l22 {x y : ZFSet} (h : y ∈ x) : y.rank < x.rank := rank_lt_of_mem h
abbrev RanksAlongMembership := @p108_l22

theorem item_A_14 (a : Ordinal) : item_A_12 a.toZFSet ∧ a.toZFSet.rank = a :=
  ⟨exists_mem_vonNeumann _, Ordinal.rank_toZFSet a⟩
abbrev OrdinalRank := @item_A_14

theorem item_A_15_pair {a : Ordinal} {x y : ZFSet} (hx : x ∈ vonNeumann a) (hy : y ∈ vonNeumann a) :
    ({x,y} : ZFSet) ∈ vonNeumann (a+1) := by
  rw [vonNeumann_add_one, mem_powerset]
  intro t ht
  rcases mem_pair.mp ht with rfl | rfl <;> assumption
abbrev PairInSuccessor := @item_A_15_pair

theorem item_A_16_pair (x y u v : ZFSet) : pair x y = pair u v ↔ x = u ∧ y = v := pair_inj
abbrev OrderedPairInjective := @item_A_16_pair

theorem item_A_17_counterexample : ∃ f : ℕ → ZFSet.{u}, ∀ n, f n ∈ f (n+1) :=
  ⟨fun n => vonNeumann n, fun n => vonNeumann_mem_vonNeumann_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩
abbrev AscendingStages := @item_A_17_counterexample

theorem item_A_17_corrected : ¬∃ f : ℕ → ZFSet.{u}, ∀ n, f (n+1) ∈ f n := by
  rintro ⟨f,h⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp mem_wf).false ⟨f,h⟩
abbrev DescendingChainsTerminate := @item_A_17_corrected

theorem p109_l38 (x : ZFSet) (h : x ≠ ∅) : ∃ y ∈ x, y ∩ x = ∅ := by
  obtain ⟨y,hy,h'⟩ := regularity x h
  exact ⟨y,hy, ZFSet.ext fun t => by rw [mem_inter, and_comm, ← mem_inter, h']⟩
abbrev FoundationWitness := @p109_l38

end Manin.ACourseInLogicForMathematicians.AppendixA
