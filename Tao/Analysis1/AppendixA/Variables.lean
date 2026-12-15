import Tao.Analysis1.AppendixA.Implication
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.ExistsUnique

/-! §A.4. A free variable is an argument, not a choice of witness. -/

namespace Tao.Analysis1.AppendixA

-- Binary splitting suffices for any finite propositional truth table.
def rows : (n : ℕ) → ((Fin n → Prop) → Prop) → Prop
  | 0, P => P (fun _ => False)
  | n + 1, P => rows n (fun v => P (Fin.cons (α := fun _ => Prop) True v)) ∧
      rows n (fun v => P (Fin.cons (α := fun _ => Prop) False v))

theorem p337_l16 (n : ℕ) (P : (Fin n → Prop) → Prop) : rows n P ↔ ∀ v, P v := by
  induction n with
  | zero =>
    constructor
    · intro h v
      have e : v = fun _ => False := funext fun i => Fin.elim0 i
      rw [e]
      exact h
    · exact fun h => h (fun _ => False)
  | succ n ih =>
    rw [rows, ih, ih]
    refine ⟨fun ⟨yes, no⟩ v => ?_, fun h => ⟨fun _ => h _, fun _ => h _⟩⟩
    have test : P (Fin.cons (α := fun _ => Prop) (v 0) (Fin.tail v)) := by
      rcases Classical.em (v 0) with h | h
      · rw [propext (iff_true_intro h)]
        exact yes _
      · rw [propext (iff_false_intro h)]
        exact no _
    rwa [Fin.cons_self_tail] at test

abbrev FinitePropositionalCases := p337_l16

abbrev p337_l28 (α : Type*) := α → Prop

abbrev OpenStatement := p337_l28

theorem p337_l38 {α : Sort*} (x y : α) : x = x ∧ (x = y → y = x) :=
  ⟨rfl, Eq.symm⟩

abbrev TypeIndependentEqualityLaws := @p337_l38

theorem p338_l09 {α : Type*} [AddCommSemigroup α] (x y : α) (m n : ℕ) :
    x + y = y + x ∧ sumShape (.matrix m n) (.vector n) = none :=
  ⟨add_comm _ _, by simp [sumShape]⟩

abbrev AdditionNeedsStructure := @p338_l09

theorem p338_l14 (x : ℝ) : x + 3 = 5 ↔ x = 2 := by
  constructor <;> intro h <;> linarith

abbrev AssignmentSolvingSum := p338_l14

theorem p338_l23 :
    let P : OpenStatement ℝ := fun x => x + 3 = 5
    (∀ x, P x ∨ ¬P x) ∧ P 2 ∧ ¬P 0 := by
  intro P
  exact ⟨fun x => p323_l38 (P x), (p338_l14 2).mpr rfl, by change (0 : ℝ) + 3 ≠ 5; norm_num⟩

abbrev AssignmentDependence := p338_l23

theorem p338_l32 (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring

abbrev AssignmentIndependentIdentity := p338_l32

theorem p338_l35 :
    (let x : ℝ := 342; x + 135 = 477) ∧
    (∀ x : ℝ, x + 135 = 477 ↔ x = 342) ∧ (2 : ℝ) + 135 ≠ 477 := by
  refine ⟨by norm_num, fun x => ?_, by norm_num⟩
  constructor <;> intro h <;> linarith

abbrev FixedAndFreeSum := p338_l35

theorem p339_l03 :
    (∀ x : ℝ, (x + 1) ^ 2 = x ^ 2 + 2 * x + 1) ∧
    (∃ x : ℝ, x + 3 = 5) ∧ ¬(∀ x : ℝ, x + 3 = 5) ∧
    ∀ x : ℝ, x ≠ 2 → x + 3 ≠ 5 :=
  ⟨p338_l32, ⟨2, (p338_l14 2).mpr rfl⟩, fun h => p338_l23.2.2 (h 0),
    fun x hx e => hx ((p338_l14 x).mp e)⟩

abbrev ClosingTwoOpenPredicates := p339_l03

variable {α : Type*}

theorem p339_l19 (S : Set α) (P : α → Prop) : (∀ x : S, P x) ↔ ∀ x ∈ S, P x :=
  ⟨fun f x hx => f ⟨x, hx⟩, fun f x => f x x.property⟩

abbrev UniversalRestriction := @p339_l19

theorem p339_l26 (P : α → Prop) : (¬∀ x, P x) ↔ ∃ x, ¬P x := not_forall

abbrev SingleCounterexample := @p339_l26

theorem p339_l28 :
    (0 < (1 : ℝ) ∧ ¬(1 : ℝ) < 1 ^ 2) ∧
    (0 < (1 / 2 : ℝ) ∧ ¬(1 / 2 : ℝ) < (1 / 2) ^ 2) ∧
    ¬∀ x : ℝ, 0 < x → x < x ^ 2 := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  have bad := h 1 one_pos
  norm_num at bad

abbrev TwoPositiveSquareCounterexamples := p339_l28

theorem p339_l31 : ¬((∃ x : ℝ, x + 3 = 5) → ∀ x : ℝ, x + 3 = 5) :=
  fun h => p339_l03.2.2.1 (h p339_l03.2.1)

abbrev WitnessDoesNotGeneralize := p339_l31

theorem p340_l06_counterexample (P : Bool → Prop) :
    (∀ b, P b) ↔ P false ∧ P true := by
  refine ⟨fun h => ⟨h _, h _⟩, fun h b => ?_⟩
  cases b
  · exact h.1
  · exact h.2

abbrev ExhaustiveBooleanExamples := p340_l06_counterexample

theorem p340_l06_corrected (S : Set α) :
    (∀ P : α → Prop, (∀ x ∈ S, P x) → ∀ x, P x) ↔ S = Set.univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall (h (fun x => x ∈ S) (fun _ hx => hx))
  · rintro rfl P h x
    exact h x (Set.mem_univ x)

abbrev TestAllPredicatesExactlyOnFullDomain := @p340_l06_corrected

theorem p340_l10 [IsEmpty α] (P : α → Prop) : (∀ x, P x) ∧ ¬∃ x, P x :=
  ⟨fun x => isEmptyElim x, fun ⟨x, _⟩ => isEmptyElim x⟩

abbrev VacuousUniversal := @p340_l10

theorem p340_l13 (x : ℝ) (h : 3 < x ∧ x < 2) : 6 < 2 * x ∧ 2 * x < 4 :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

abbrev DoubleReversedBounds := p340_l13

abbrev p340_l25 := @Exists

abbrev ExistentialQuantifier := @p340_l25

theorem p340_l27 (P : α → Prop) :
    (∃! x, P x) ↔ (∃ x, P x) ∧ ∀ x y, P x → P y → x = y := by
  constructor
  · intro h
    exact ⟨h.exists, fun _ _ hx hy => h.unique hx hy⟩
  · rintro ⟨⟨x, hx⟩, hu⟩
    exact ⟨x, hx, fun y hy => hu y x hy hx⟩

abbrev ExistenceWithUniqueness := @p340_l27

theorem p340_l31 :
    let P := fun x : ℝ => x ^ 2 + 2 * x - 8 = 0
    P 2 ∧ P (-4) ∧ (∃ x, P x) ∧ ¬∃! x, P x := by
  intro P
  have a : P 2 := by unfold P; norm_num
  have b : P (-4) := by unfold P; norm_num
  exact ⟨a, b, ⟨2, a⟩, fun h => (by norm_num : (2 : ℝ) ≠ -4) (h.unique a b)⟩

abbrev EitherRootWitnessesExistence := p340_l31

theorem p340_l37 (P : α → Prop) :
    ((∀ x, P x) ↔ ¬∃ x, ¬P x) ∧ ((∃ x, P x) ↔ Nonempty {x // P x}) :=
  ⟨⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun k => h ⟨x, k⟩)⟩,
    ⟨fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩, fun ⟨x⟩ => ⟨x, x.property⟩⟩⟩

abbrev OpponentOrPlayerChooses := @p340_l37

theorem p341_l07 : (∀ P : α → Prop, (∀ x, P x) → ∃ x, P x) ↔ Nonempty α := by
  constructor
  · intro h
    obtain ⟨x, _⟩ := h (fun _ => True) (fun _ => trivial)
    exact ⟨x⟩
  · rintro ⟨x⟩ P h
    exact ⟨x, h x⟩

abbrev UniversalImpliesExistentialIffInhabited := @p341_l07

theorem p341_l11 : (∀ x : ℝ, 3 < x ∧ x < 2 → 6 < 2 * x ∧ 2 * x < 4) ∧
    ¬∃ x : ℝ, (3 < x ∧ x < 2) ∧ 6 < 2 * x ∧ 2 * x < 4 := by
  refine ⟨p340_l13, ?_⟩
  rintro ⟨x, ⟨a, b⟩, _⟩
  linarith

abbrev ReversedBoundsHaveNoWitness := p341_l11

theorem p341_l16 (S : Set α) (P : α → Prop) : (∃ x : S, P x) ↔ ∃ x ∈ S, P x :=
  ⟨fun ⟨x, h⟩ => ⟨x, x.property, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

abbrev ExistentialRestriction := @p341_l16

end Tao.Analysis1.AppendixA
