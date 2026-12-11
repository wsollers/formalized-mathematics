import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.ThreeOrders
import Init.Data.Nat.Lcm

/-! Positive-integer orders: Section 1.3, Exercises 3 and 4 (PDF 27).
Positive integers exclude zero; the adjoined top is represented by none.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

abbrev PositiveInteger := {n : Nat // 0 < n}

def positiveIntegerOrder : PartialOrderData PositiveInteger where
  le := fun a b => a.val ≤ b.val
  refl := fun _ => Nat.le_refl _
  antisymm := fun h h' => Subtype.ext (Nat.le_antisymm h h')
  trans := Nat.le_trans

def positiveIntegerWithTopOrder : PartialOrderData (Option PositiveInteger) where
  le := fun a b => match a, b with
    | _, none => True
    | none, some _ => False
    | some a, some b => a.val ≤ b.val
  refl := by intro a; cases a <;> simp
  antisymm := by
    intro a b h h'
    cases a with
    | none => cases b <;> simp_all
    | some a =>
      cases b with
      | none => exact False.elim h'
      | some b => exact congrArg some (Subtype.ext (Nat.le_antisymm h h'))
  trans := by
    intro a b c h h'
    cases c with
    | none => trivial
    | some c =>
      cases b with
      | none => exact False.elim h'
      | some b =>
        cases a with
        | none => exact False.elim h
        | some a => exact Nat.le_trans h h'

theorem natPredicateMinimum (S : Nat → Prop) (hne : ∃ n, S n) :
    ∃ n, S n ∧ ∀ m, S m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := hne
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ S m
    · obtain ⟨m, hmn, hm⟩ := h
      exact ih m hmn hm
    · refine ⟨n, hn, ?_⟩
      intro m hm
      have : ¬ m < n := fun hmn => h ⟨m, hmn, hm⟩
      omega

theorem positiveIntegerWithTopSuprema (S : SetOf (Option PositiveInteger)) :
    ∃ u, leastUpperBound positiveIntegerWithTopOrder S u := by
  classical
  by_cases h : ∃ n : PositiveInteger, upperBound positiveIntegerWithTopOrder S (some n)
  · obtain ⟨n, hn, hmin⟩ := natPredicateMinimum
      (fun n => ∃ hp : 0 < n, upperBound positiveIntegerWithTopOrder S (some ⟨n, hp⟩))
      (by obtain ⟨n, hn⟩ := h; exact ⟨n.val, n.property, hn⟩)
    obtain ⟨hp, hu⟩ := hn
    refine ⟨some ⟨n, hp⟩, hu, ?_⟩
    intro v hv
    cases v with
    | none => trivial
    | some v => exact hmin v.val ⟨v.property, hv⟩
  · refine ⟨none, ?_, ?_⟩
    · intro s hs; trivial
    · intro v hv
      cases v with
      | none => trivial
      | some v => exact False.elim (h ⟨v, hv⟩)

theorem exercise_3 : ¬ completeLattice positiveIntegerOrder ∧
    completeLattice positiveIntegerWithTopOrder := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (h.2 (fun _ => True)).1
    have hbad := hu.1 ⟨u.val + 1, by omega⟩ trivial
    change u.val + 1 ≤ u.val at hbad
    omega
  · apply exercise_10 positiveIntegerWithTopOrder positiveIntegerWithTopSuprema
    refine ⟨some ⟨1, by decide⟩, ?_⟩
    intro a
    cases a with
    | none => trivial
    | some a => exact a.property
abbrev CompletenessOfPositiveIntegerChain := exercise_3

def positiveDivisibilityOrder : PartialOrderData PositiveInteger where
  le := fun a b => a.val ∣ b.val
  refl := fun _ => Nat.dvd_refl _
  antisymm := fun h h' => Subtype.ext (Nat.dvd_antisymm h h')
  trans := Nat.dvd_trans

def positiveDivisibilityOperations : LatticeOperations positiveDivisibilityOrder where
  join := fun a b => ⟨Nat.lcm a.val b.val, Nat.lcm_pos a.property b.property⟩
  meet := fun a b => ⟨Nat.gcd a.val b.val, Nat.gcd_pos_of_pos_left _ a.property⟩
  le_join_left := fun a b => Nat.dvd_lcm_left a.val b.val
  le_join_right := fun a b => Nat.dvd_lcm_right a.val b.val
  join_le := fun _ _ _ => Nat.lcm_dvd
  meet_le_left := fun a b => Nat.gcd_dvd_left a.val b.val
  meet_le_right := fun a b => Nat.gcd_dvd_right a.val b.val
  le_meet := fun _ _ _ => Nat.dvd_gcd

theorem exercise_4 : lattice positiveDivisibilityOrder ∧
    ¬ completeLattice positiveDivisibilityOrder := by
  refine ⟨operationsGiveLattice positiveDivisibilityOperations, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := (h.2 (fun _ => True)).1
  have hdvd := hu.1 ⟨u.val + 1, by omega⟩ trivial
  have hle := Nat.le_of_dvd u.property hdvd
  change u.val + 1 ≤ u.val at hle
  omega
abbrev PositiveDivisibilityLattice := exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
