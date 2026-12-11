import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Section 1.3: Small orders and failures of completeness -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

theorem boundedRationalIntervalNotComplete :
    IsLeast (Set.Icc (0 : ℚ) 2) 0 ∧ IsGreatest (Set.Icc (0 : ℚ) 2) 2 ∧
      ¬ ∃ q : ℚ, IsLUB {r : ℚ | 0 ≤ r ∧ r ≤ 2 ∧ r ^ 2 < 2} q := by
  refine ⟨⟨by norm_num, fun _ h => h.1⟩, ⟨by norm_num, fun _ h => h.2⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos := Real.sqrt_nonneg (2 : ℝ)
  have h1 : (1 : ℚ) ≤ q := hq.1 (by norm_num)
  have h1' : (1 : ℝ) ≤ q := by exact_mod_cast h1
  rcases lt_trichotomy (q : ℝ) (Real.sqrt 2) with h | h | h
  · obtain ⟨r, hqr, hrs⟩ := exists_rat_btwn h
    have hr0 : (0 : ℝ) ≤ r := by linarith
    have hr2 : (r : ℝ) ≤ 2 := by nlinarith
    have hrsq : (r : ℝ) ^ 2 < 2 := by nlinarith
    have hrmem : 0 ≤ r ∧ r ≤ 2 ∧ r ^ 2 < 2 := by exact_mod_cast And.intro hr0 (And.intro hr2 hrsq)
    have hrq : (r : ℝ) ≤ q := by exact_mod_cast hq.1 hrmem
    exact (not_le_of_gt hqr) hrq
  · exact irrational_sqrt_two ⟨q, h⟩
  · obtain ⟨r, hsr, hrq⟩ := exists_rat_btwn h
    have hub : r ∈ upperBounds {s : ℚ | 0 ≤ s ∧ s ≤ 2 ∧ s ^ 2 < 2} := by
      intro s hs
      have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hs.1
      have hssq : (s : ℝ) ^ 2 < 2 := by exact_mod_cast hs.2.2
      have hle : (s : ℝ) ≤ r := by nlinarith
      exact_mod_cast hle
    have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq.2 hub
    exact (not_le_of_gt hrq) hqr
abbrev BoundedRationalIntervalNotComplete := @boundedRationalIntervalNotComplete

/-- The two minimal points are numbered 0,1 and the two maximal points 2,3. -/
theorem fourPointSetWithoutLeastUpperBound :
    ∃ P : PartialOrder (Fin 4),
      (∀ a b, P.le a b ↔ a = b ∨ (a.val < 2 ∧ 2 ≤ b.val)) ∧
      @upperBounds (Fin 4) P.toLE {0, 1} = {2, 3} ∧
      ¬ ∃ a, @IsLUB (Fin 4) P.toLE {0, 1} a := by
  let P : PartialOrder (Fin 4) := {
    le := fun a b => a = b ∨ (a.val < 2 ∧ 2 ≤ b.val)
    lt := fun a b => a.val < 2 ∧ 2 ≤ b.val
    lt_iff_le_not_ge := by decide
    le_refl := fun _ => Or.inl rfl
    le_trans := by decide
    le_antisymm := by decide }
  refine ⟨P, fun _ _ => Iff.rfl, ?_, ?_⟩
  · ext a
    change (∀ x : Fin 4, x ∈ ({0, 1} : Set (Fin 4)) →
      x = a ∨ (x.val < 2 ∧ 2 ≤ a.val)) ↔ a ∈ ({2, 3} : Set (Fin 4))
    fin_cases a <;> decide
  · simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_setOf_eq]
    change ¬ ∃ a : Fin 4, (∀ x : Fin 4, x ∈ ({0, 1} : Set (Fin 4)) →
      x = a ∨ (x.val < 2 ∧ 2 ≤ a.val)) ∧
      ∀ b : Fin 4, (∀ x : Fin 4, x ∈ ({0, 1} : Set (Fin 4)) →
        x = b ∨ (x.val < 2 ∧ 2 ≤ b.val)) → a = b ∨ (a.val < 2 ∧ 2 ≤ b.val)
    decide
abbrev FourPointSetWithoutLeastUpperBound := @fourPointSetWithoutLeastUpperBound

theorem twoElementPartialOrders (P : PartialOrder (Fin 2)) :
    @IsAntichain (Fin 2) P.le Set.univ ∨
      Nonempty (@OrderIso (Fin 2) (Fin 2) P.toLE inferInstance) := by
  classical
  have reflP (a : Fin 2) : P.le a a := P.le_refl a
  by_cases h01 : P.le 0 1
  · have h10 : ¬ P.le 1 0 := fun h => by
      have h' := P.le_antisymm 0 1 h01 h
      exact (by decide : (0 : Fin 2) ≠ 1) h'
    right
    exact ⟨{ toEquiv := Equiv.refl _
             map_rel_iff' := by
               intro a b
               change a.val ≤ b.val ↔ P.le a b
               fin_cases a <;> fin_cases b
               · exact iff_of_true (by decide) (reflP 0)
               · exact iff_of_true (by decide) h01
               · exact iff_of_false (by decide) h10
               · exact iff_of_true (by decide) (reflP 1) }⟩
  · by_cases h10 : P.le 1 0
    · right
      exact ⟨{ toEquiv := Equiv.swap 0 1
               map_rel_iff' := by
                 intro a b
                 change ((Equiv.swap (0 : Fin 2) 1) a).val ≤ ((Equiv.swap (0 : Fin 2) 1) b).val ↔ P.le a b
                 fin_cases a <;> fin_cases b
                 · exact iff_of_true (by decide) (reflP 0)
                 · exact iff_of_false (by decide) h01
                 · exact iff_of_true (by decide) h10
                 · exact iff_of_true (by decide) (reflP 1) }⟩
    · left
      intro a _ b _ hab
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact h01
      · exact h10
      · exact False.elim (hab rfl)
abbrev TwoElementPartialOrders := @twoElementPartialOrders

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
