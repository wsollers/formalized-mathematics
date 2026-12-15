import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Bounded

namespace Zoerich.MathematicalAnalysis1.AppendixA

-- A.1. A tagged union counts separate occurrences, even for identical types.
theorem p578_l05 (A B : Type*) [Fintype A] [Fintype B] :
    Fintype.card (A ⊕ B) = Fintype.card A + Fintype.card B :=
  Fintype.card_sum
abbrev CountingSeparateCollections := @p578_l05

-- At resolution ε, replacing the whole object by one of its points
-- changes every range measurement by less than ε.
theorem p578_l29 {M : Type*} [MetricSpace M] {S : Set M} {ε : ℝ}
    (hb : Bornology.IsBounded S) (hs : Metric.diam S < ε) {p : M} (hp : p ∈ S)
    {x : M} (hx : x ∈ S) (observer : M) :
    |dist x observer - dist p observer| < ε :=
  (abs_dist_sub_le x p observer).trans_lt ((Metric.dist_le_diam_of_mem hb hx hp).trans_lt hs)
abbrev PointModelRangeError := @p578_l29

-- A.2
theorem p579_l10 {A B : Type*} [Fintype A] [Fintype B]
    (ha : Fintype.card A = 2) (hb : Fintype.card B = 3) :
    Fintype.card (A ⊕ B) = 5 := by
  rw [p578_l05, ha, hb]
abbrev TwoAndThreeOfAnyKind := @p579_l10

theorem p579_l14 (a b : ℤ) : a + b = b + a := add_comm a b
abbrev IntegerAdditionCommutes := @p579_l14

theorem p579_l29 {X Y : Type*} [Preorder Y] (f : X → Y) (available : Set X) (y : Y) :
    IsGreatest (f '' available) y ↔
      ∃ x ∈ available, f x = y ∧ IsMaxOn f available x := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, rfl, isMaxOn_iff.mpr fun z hz => h ⟨z, hz, rfl⟩⟩
  · rintro ⟨x, hx, rfl, h⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact isMaxOn_iff.mp h z hz
abbrev BestAttainableOutcome := @p579_l29

end Zoerich.MathematicalAnalysis1.AppendixA
