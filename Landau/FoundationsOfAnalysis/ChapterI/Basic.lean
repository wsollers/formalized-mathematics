import Lean.Elab.Tactic.Omega

/-!
# Positive natural numbers and the five Peano axioms

Source: SRC-000372, Chapter I §1, printed pp. 1–2 (PDF 15–16).
`Natural` is exactly the positive part of Lean's `Nat`. Zero is not a value of
this type. The numbered axioms are realized by definitions and proved facts,
not introduced as additional logical axioms. See REPRESENTATION.md.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis

universe u

/-- Existence with uniqueness of the witness, including function witnesses. -/
def UniqueExists {α : Sort u} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-- One of three propositions holds, and no two can hold together. -/
def ExactlyOneOfThree (P Q R : Prop) : Prop :=
  (P ∨ Q ∨ R) ∧ ¬ (P ∧ Q) ∧ ¬ (P ∧ R) ∧ ¬ (Q ∧ R)

namespace ChapterI

/-- Landau's naturals start at one. The proof field excludes zero. -/
structure Natural where
  val : Nat
  positive : 0 < val
deriving DecidableEq

theorem natural_ext {x y : Natural} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

@[simp] theorem natural_eq_iff (x y : Natural) : x = y ↔ x.val = y.val :=
  ⟨congrArg Natural.val, natural_ext⟩

/-- Axiom 1: the distinguished element one belongs to the domain. -/
def axiom_1 : Natural := ⟨1, by decide⟩
abbrev OneIsANaturalNumber := axiom_1

instance instOfNatOne : OfNat Natural 1 := ⟨axiom_1⟩

@[simp] theorem one_val : (1 : Natural).val = 1 := rfl

def successor (x : Natural) : Natural := ⟨x.val + 1, by omega⟩

@[simp] theorem successor_val (x : Natural) : (successor x).val = x.val + 1 := rfl

/-- Axiom 2: the successor operation is total and single-valued. -/
theorem axiom_2 (x : Natural) : UniqueExists (fun y => y = successor x) := by
  exact ⟨successor x, rfl, fun _ h => h⟩
abbrev SuccessorExistsUniquely := axiom_2

/-- Axiom 3: one is not a successor. -/
theorem axiom_3 (x : Natural) : successor x ≠ 1 := by
  have hx := x.positive
  simp only [ne_eq, natural_eq_iff, successor_val, one_val]
  omega
abbrev SuccessorIsNotOne := axiom_3

/-- Axiom 4: the successor operation is injective. -/
theorem axiom_4 {x y : Natural} (h : successor x = successor y) : x = y := by
  apply natural_ext
  have := congrArg Natural.val h
  simp only [successor_val] at this
  omega
abbrev SuccessorIsInjective := @axiom_4

/-- Axiom 5: a predicate containing one and closed under successor holds everywhere. -/
theorem axiom_5 (P : Natural → Prop) (base : P 1)
    (step : ∀ x, P x → P (successor x)) : ∀ x, P x := by
  have all : ∀ n : Nat, P ⟨n + 1, by omega⟩ := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact step _ ih
  intro x
  have hx := x.positive
  have eq : x = ⟨(x.val - 1) + 1, by omega⟩ :=
    natural_ext (by change x.val = (x.val - 1) + 1; omega)
  rw [eq]
  exact all _
abbrev InductionFromOne := axiom_5

/-- Theorem 1, printed p. 3 (PDF 17): distinct numbers have distinct successors. -/
theorem theorem_1 {x y : Natural} (h : x ≠ y) : successor x ≠ successor y :=
  fun eq => h (axiom_4 eq)
abbrev SuccessorPreservesInequality := @theorem_1

/-- Theorem 2, printed p. 3 (PDF 17): successor has no fixed point. -/
theorem theorem_2 (x : Natural) : successor x ≠ x := by
  apply axiom_5 (fun x => successor x ≠ x) (axiom_3 1)
  intro y ih
  exact theorem_1 ih
abbrev SuccessorHasNoFixedPoint := theorem_2

/-- Theorem 3, printed pp. 3–4 (PDF 17–18): every non-one has a unique predecessor. -/
theorem theorem_3 (x : Natural) (h : x ≠ 1) :
    UniqueExists (fun u => x = successor u) := by
  have hx := x.positive
  have hn : x.val ≠ 1 := by simpa only [ne_eq, natural_eq_iff, one_val] using h
  let u : Natural := ⟨x.val - 1, by omega⟩
  refine ⟨u, natural_ext (by simp [u]; omega), ?_⟩
  intro v hv
  apply natural_ext
  have hv' := congrArg Natural.val hv
  simp only [successor_val] at hv'
  dsimp [u]
  omega
abbrev NonOneHasUniquePredecessor := theorem_3

end ChapterI
end Landau.FoundationsOfAnalysis
