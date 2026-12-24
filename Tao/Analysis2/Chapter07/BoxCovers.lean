import Tao.Analysis2.Chapter07.OpenBoxes
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Rat

/-! Section 7.2, PDF 162. Work with all at most countable index
types. This includes empty families and avoids padding a finite cover. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n : ℕ} {J : Type}

def definition_7_2_3 (A : J → BoxData n) (s : Set (Coordinates n)) :=
  s ⊆ ⋃ j, inside (A j)

abbrev Covers (A : J → BoxData n) (s : Set (Coordinates n)) := definition_7_2_3 A s

def coverPrices (s : Set (Coordinates n)) : Set ℝ≥0∞ :=
  {r | ∃ (J : Type), Countable J ∧ ∃ A : J → BoxData n, Covers A s ∧
    r = ∑' j, cost (A j)}

def definition_7_2_4 (s : Set (Coordinates n)) := sInf (coverPrices s)
abbrev outer (s : Set (Coordinates n)) := definition_7_2_4 s

theorem outer_le_cost [Countable J] {A : J → BoxData n} {s : Set (Coordinates n)}
    (h : Covers A s) : outer s ≤ ∑' j, cost (A j) :=
  sInf_le (show _ ∈ coverPrices s from ⟨J,inferInstance,A,h,rfl⟩)

theorem le_outer {s : Set (Coordinates n)} {v : ℝ≥0∞}
    (h : ∀ {J : Type} [Countable J] (A : J → BoxData n),
      Covers A s → v ≤ ∑' j, cost (A j)) : v ≤ outer s := by
  refine le_sInf ?_
  rintro _ ⟨J,hJ,A,ha,rfl⟩
  exact h A ha

theorem outer_le_single {s : Set (Coordinates n)} (B : BoxData n) (h : s ⊆ inside B) :
    outer s ≤ cost B := by
  have hu : Covers (fun _ : Unit => B) s := fun x hx => mem_iUnion.mpr ⟨(),h hx⟩
  simpa using outer_le_cost hu

theorem p162_l09 [Countable J] {H : Set (Coordinates n) → Prop}
    {m : Set (Coordinates n) → ℝ≥0∞} (goal : MeasureGoal H m)
    (boxes : ∀ B, m (inside B) = cost B) {s : Set (Coordinates n)}
    (hs : H s) {A : J → BoxData n} (h : Covers A s) : m s ≤ ∑' j, cost (A j) := by
  have ha (j) := goal.borel _ (.inl (p161_l38 (A j)))
  have hu := (goal.sigma _ ha).1
  exact (goal.mono _ _ hs hu h).trans ((goal.countableSubadd _ ha).trans_eq
    (tsum_congr fun j => boxes (A j)))

abbrev BoundByAnyBoxCover := @p162_l09

theorem p162_l26 {H : Set (Coordinates n) → Prop}
    {m : Set (Coordinates n) → ℝ≥0∞} (goal : MeasureGoal H m)
    (boxes : ∀ B, m (inside B) = cost B) {s : Set (Coordinates n)}
    (hs : H s) : m s ≤ outer s :=
  le_outer fun _ h => p162_l09 goal boxes hs h

abbrev BoundByOuterMeasure := @p162_l26

theorem p162_l50 (s : Set (Coordinates n)) : 0 ≤ outer s :=
  bot_le

abbrev NonnegativeOuterMeasure := @p162_l50

theorem p162_l55 (n : ℕ) :
    ∃ x : (Fin n → ℚ) → Coordinates n,
      Covers (fun q => shiftBox (x q) (unitBox n)) univ := by
  refine ⟨fun q i => q i,fun y _ => ?_⟩
  have h (i : Fin n) := exists_rat_btwn (show y i - 1 < y i from sub_lt_self _ zero_lt_one)
  choose q hq using h
  refine mem_iUnion.mpr ⟨q,fun i => ?_⟩
  change (q i : ℝ) + 0 < y i ∧ y i < (q i : ℝ) + 1
  simpa [sub_lt_iff_lt_add] using (hq i).symm

abbrev RationalShiftsCoverSpace := p162_l55

theorem p162_l53 (s : Set (Coordinates n)) : (coverPrices s).Nonempty := by
  obtain ⟨x,h⟩ := p162_l55 n
  exact ⟨_,(Fin n → ℚ),inferInstance,fun q => shiftBox (x q) (unitBox n),
    fun y _ => h (mem_univ y),rfl⟩

abbrev EverySetHasBoxCover := @p162_l53

end

end Tao.Analysis2.Chapter07
