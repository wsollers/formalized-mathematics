import Landau.FoundationsOfAnalysis.ChapterI.Addition

/-!
# Auxiliary objects in the proofs of addition

SRC-000372, printed pp. 2–8 (PDF 16–22). Landau explicitly names several
induction sets `M`. Each is a predicate on positive naturals, with the fixed
parameters exposed. They are definitions, not assumptions that their members
exhaust the domain. The numbered results already prove the corresponding
universal conclusions. The local functions used to construct addition are
recorded as functions, with their recursion equations proved below.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI
namespace Section1

/-- The equality/nonidentity alternatives, printed p. 1, PDF 15, line 17. -/
theorem unnumbered_supporting_result_p015_l017_o01 (x y : Natural) :
    x = y ∨ x ≠ y := by
  exact Decidable.em (x = y)
abbrev NaturalEqualityDichotomy := unnumbered_supporting_result_p015_l017_o01

/-- The explanation following Axiom 4, printed p. 2, PDF 16, line 50. -/
theorem unnumbered_supporting_result_p016_l050_o01 (x : Natural) :
    (¬ ∃ u, successor u = x) ∨ UniqueExists (fun u => successor u = x) := by
  classical
  by_cases h : ∃ u, successor u = x
  · obtain ⟨u, hu⟩ := h
    exact Or.inr ⟨u, hu, fun v hv => axiom_4 (hv.trans hu.symm)⟩
  · exact Or.inl h
abbrev PredecessorIsAbsentOrUnique := unnumbered_supporting_result_p016_l050_o01

end Section1
namespace Section2

/-- The induction set in Theorem 2 (printed p. 3, PDF 17, line 24). -/
def unnumbered_definition_p017_l024_o01 (x : Natural) : Prop := successor x ≠ x
abbrev SuccessorNonfixedPointInductionSet := unnumbered_definition_p017_l024_o01

/-- The induction set in Theorem 3 (printed p. 3, PDF 17, line 49). -/
def unnumbered_definition_p017_l049_o01 (x : Natural) : Prop :=
  x = 1 ∨ ∃ u, x = successor u
abbrev OneOrSuccessorInductionSet := unnumbered_definition_p017_l049_o01

/-- The agreement set for the two candidate functions, printed p. 4. -/
def unnumbered_definition_p018_l042_o01 (a b : Natural → Natural)
    (y : Natural) : Prop := a y = b y
abbrev AdditionCandidateAgreementSet := unnumbered_definition_p018_l042_o01

/-- Part A of Theorem 4: uniqueness for each fixed first argument. -/
theorem unnumbered_supporting_result_p018_l025_o01 (x : Natural)
    (a b : Natural → Natural)
    (ha : a 1 = successor x) (hb : b 1 = successor x)
    (has : ∀ y, a (successor y) = successor (a y))
    (hbs : ∀ y, b (successor y) = successor (b y)) : a = b := by
  funext y
  apply axiom_5 (AdditionCandidateAgreementSet a b) (ha.trans hb.symm) _ y
  intro z ih
  change a (successor z) = b (successor z)
  rw [has, hbs]
  exact congrArg successor ih
abbrev FixedFirstArgumentAdditionIsUnique := unnumbered_supporting_result_p018_l025_o01

/-- The existence induction set in Part B of Theorem 4, printed p. 5. -/
def unnumbered_definition_p019_l017_o01 (x : Natural) : Prop :=
  ∃ f : Natural → Natural,
    f 1 = successor x ∧ ∀ y, f (successor y) = successor (f y)
abbrev AdditionExistenceInductionSet := unnumbered_definition_p019_l017_o01

/-- Part B's function for the first argument one, PDF 19, line 24. -/
def unnumbered_definition_p019_l024_o01 (y : Natural) : Natural := successor y
abbrev AdditionBaseCandidate := unnumbered_definition_p019_l024_o01

/-- Part B's successor construction, PDF 19, line 34. -/
def unnumbered_definition_p019_l034_o01 (f : Natural → Natural)
    (y : Natural) : Natural := successor (f y)
abbrev AdditionSuccessorCandidate := unnumbered_definition_p019_l034_o01

/-- Verification of the base construction, PDF 19, line 26. -/
theorem unnumbered_supporting_result_p019_l026_o01 :
    AdditionBaseCandidate 1 = successor 1 ∧
      ∀ y, AdditionBaseCandidate (successor y) = successor (AdditionBaseCandidate y) :=
  ⟨rfl, fun _ => rfl⟩
abbrev AdditionBaseCandidateSatisfiesRecursion := unnumbered_supporting_result_p019_l026_o01

/-- Verification of the successor construction, PDF 19, line 35. -/
theorem unnumbered_supporting_result_p019_l035_o01 (x : Natural)
    (f : Natural → Natural) (h1 : f 1 = successor x)
    (hs : ∀ y, f (successor y) = successor (f y)) :
    AdditionSuccessorCandidate f 1 = successor (successor x) ∧
      ∀ y, AdditionSuccessorCandidate f (successor y) =
        successor (AdditionSuccessorCandidate f y) := by
  exact ⟨congrArg successor h1, fun y => congrArg successor (hs y)⟩
abbrev AdditionSuccessorCandidateSatisfiesRecursion := unnumbered_supporting_result_p019_l035_o01

/-- Part B's existence conclusion, PDF 19, line 43, proved by its induction. -/
theorem unnumbered_supporting_result_p019_l043_o01 (x : Natural) :
    AdditionExistenceInductionSet x := by
  apply axiom_5 AdditionExistenceInductionSet _ _ x
  · exact ⟨AdditionBaseCandidate, AdditionBaseCandidateSatisfiesRecursion⟩
  · rintro z ⟨f, h1, hs⟩
    exact ⟨AdditionSuccessorCandidate f, AdditionSuccessorCandidateSatisfiesRecursion z f h1 hs⟩
abbrev AdditionExistsForEachFirstArgument := unnumbered_supporting_result_p019_l043_o01

/-- Theorem 5's induction set, PDF 19, line 47. -/
def unnumbered_definition_p019_l047_o01 (x y z : Natural) : Prop :=
  (x + y) + z = x + (y + z)
abbrev AdditionAssociativityInductionSet := unnumbered_definition_p019_l047_o01

/-- Theorem 6's induction set, PDF 20, line 8. -/
def unnumbered_definition_p020_l008_o01 (y x : Natural) : Prop := x + y = y + x
abbrev AdditionCommutativityInductionSet := unnumbered_definition_p020_l008_o01

/-- Left recursion equation used explicitly in Theorem 6, PDF 20, line 14. -/
theorem unnumbered_supporting_result_p020_l014_o01 (y : Natural) :
    1 + y = successor y := by
  rw [theorem_6]
  exact addition_recursion.1 y
abbrev OnePlusIsSuccessor := unnumbered_supporting_result_p020_l014_o01

/-- Left successor equation used explicitly in Theorem 6, PDF 20, line 28. -/
theorem unnumbered_supporting_result_p020_l028_o01 (x y : Natural) :
    successor x + y = successor (x + y) := by
  apply natural_ext
  simp only [add_val, successor_val]
  omega
abbrev SuccessorPlusIsSuccessorOfSum := unnumbered_supporting_result_p020_l028_o01

/-- Theorem 7's induction set, PDF 20, line 38. -/
def unnumbered_definition_p020_l038_o01 (x y : Natural) : Prop := y ≠ x + y
abbrev AdditionChangesOperandInductionSet := unnumbered_definition_p020_l038_o01

/-- Theorem 8's induction set for fixed distinct y and z, PDF 21, line 7. -/
def unnumbered_definition_p021_l007_o01 (y z x : Natural) : Prop := x + y ≠ x + z
abbrev AdditionCancellationInductionSet := unnumbered_definition_p021_l007_o01

/-- Theorem 9's induction set: at least one of the three cases, PDF 21, line 48.
Uniqueness of differences is a consequence, not an extra restriction on this set. -/
def unnumbered_definition_p021_l048_o01 (x y : Natural) : Prop :=
  x = y ∨ (∃ u, x = y + u) ∨ ∃ v, y = x + v
abbrev AdditiveTrichotomyInductionSet := unnumbered_definition_p021_l048_o01

end Section2
end Landau.FoundationsOfAnalysis.ChapterI
