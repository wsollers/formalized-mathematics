import OSearcoid.MetricSpaces.AppendixB.Order
import OSearcoid.MetricSpaces.AppendixB.Families
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

noncomputable section
namespace OSearcoid.MetricSpaces.AppendixB
open Set

theorem example_b_21_1_rat : ¬OrderCompleteForNonemptyBoundedSets ℚ := by
  intro complete
  let r := Real.sqrt 2
  let cut := {q : ℚ | (q : ℝ) < r}
  obtain ⟨low, below⟩ := exists_rat_lt r
  obtain ⟨high, above⟩ := exists_rat_gt r
  have bounded : BddAbove cut := by
    refine ⟨high, fun q inside => ?_⟩
    exact_mod_cast (le_of_lt (lt_trans (show (q : ℝ) < r from inside) above))
  obtain ⟨u, sharp⟩ := complete cut ⟨low, below⟩ bounded
  rcases lt_trichotomy (u : ℝ) r with smaller | equal | larger
  · obtain ⟨v, greater, member⟩ := exists_rat_btwn smaller
    exact greater.not_ge (by exact_mod_cast sharp.1 (show v ∈ cut from member))
  · exact irrational_sqrt_two ⟨u, equal⟩
  · obtain ⟨v, greater, less⟩ := exists_rat_btwn larger
    have upper : v ∈ upperBounds cut := by
      intro q member
      exact_mod_cast (le_of_lt (lt_trans (show (q : ℝ) < r from member) greater))
    exact less.not_ge (by exact_mod_cast sharp.2 upper)
abbrev RationalOrderHasAMissingCut := example_b_21_1_rat

theorem example_b_21_1_complex : ¬∃ order : LinearOrder ℂ,
    letI := order
    IsStrictOrderedRing ℂ := by
  rintro ⟨order, compatible⟩
  letI : LinearOrder ℂ := order
  letI : IsStrictOrderedRing ℂ := compatible
  have impossible := sq_nonneg Complex.I
  rw [Complex.I_sq] at impossible
  exact (neg_lt_zero.mpr zero_lt_one).not_ge impossible
abbrev ComplexMultiplicationPrecludesAFieldOrder := example_b_21_1_complex

def example_b_21_1 (K : Type*) [Field K] [ConditionallyCompleteLinearOrder K]
    [IsStrictOrderedRing K] : K ≃+*o ℝ :=
  ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K ℝ
abbrev CompleteOrderedFieldCopyOfTheReals := example_b_21_1

def example_b_21_2_horizontal : ℝ ≃o {p : ℝ × ℝ | p.2 = 0} where
  toFun r := ⟨(r, 0), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
  map_rel_iff' := by
    intro a b
    change (a ≤ b ∧ (0 : ℝ) ≤ 0) ↔ a ≤ b
    simp
abbrev RealOrderOnTheHorizontalAxis := example_b_21_2_horizontal

def example_b_21_2_vertical : ℝ ≃o {p : ℝ × ℝ | p.1 = 0} where
  toFun r := ⟨(0, r), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  map_rel_iff' := by
    intro a b
    change ((0 : ℝ) ≤ 0 ∧ a ≤ b) ↔ a ≤ b
    simp
abbrev RealOrderOnTheVerticalAxis := example_b_21_2_vertical

theorem p292_l21 :
    (∀ p : Fin 2 → ℝ, (example_b_9_2_plane p).2 = 0 ↔
      ∀ i : Fin 2, i ≠ 0 → p i = 0) ∧
    (∀ p : Fin 2 → ℝ, (example_b_9_2_plane p).1 = 0 ↔
      ∀ i : Fin 2, i ≠ 1 → p i = 0) := by
  constructor
  · intro p
    refine ⟨fun axis i other => ?_, fun fixed => fixed 1 one_ne_zero⟩
    fin_cases i
    · exact (other rfl).elim
    · exact axis
  · intro p
    refine ⟨fun axis i other => ?_, fun fixed => fixed 0 zero_ne_one⟩
    fin_cases i
    · exact axis
    · exact (other rfl).elim
abbrev PlaneAxesAreTheTwoCoordinateSlicesThroughZero := p292_l21

theorem example_b_21_3 (m n : ℕ+) (shorter : m < n) :
    ∃ S : Submodule ℝ (Fin n.val → ℝ), ∃ e : (Fin m.val → ℝ) ≃ₗ[ℝ] S,
      ∀ x (i : Fin n.val), (e x).val i = if small : i.val < m.val then x ⟨i.val, small⟩ else 0 := by
  let extend : (Fin m.val → ℝ) →ₗ[ℝ] (Fin n.val → ℝ) :=
    { toFun := fun x i => if small : i.val < m.val then x ⟨i.val, small⟩ else 0
      map_add' := by intro x y; funext i; by_cases small : i.val < m.val <;> simp [small]
      map_smul' := by intro c x; funext i; by_cases small : i.val < m.val <;> simp [small] }
  have injective : Function.Injective extend := by
    intro x y same
    funext i
    have agree := congrFun same ⟨i.val, lt_trans i.isLt (show m.val < n.val from shorter)⟩
    simpa [extend, i.isLt] using agree
  exact ⟨extend.range, LinearEquiv.ofInjective extend injective, fun _ _ => rfl⟩
abbrev EmbedLowerDimensionalRealCoordinatesByZeroPadding := example_b_21_3

end OSearcoid.MetricSpaces.AppendixB
