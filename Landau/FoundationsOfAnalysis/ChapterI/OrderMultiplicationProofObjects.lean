import Landau.FoundationsOfAnalysis.ChapterI.Multiplication

/-!
# Auxiliary objects in the ordering and multiplication proofs

SRC-000372, printed pp. 13–17 (PDF 27–31). The lower-bound predicate is the
particular set in Landau's least-element argument, with no decidability
assumption. Multiplication's candidate functions are distinct source objects
from addition's candidates, even where their agreement predicates coincide.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI
namespace Section3

/-- The set M of lower bounds for the given set N, PDF 27, line 23. -/
def unnumbered_definition_p027_l023_o01 (N : Natural → Prop) (x : Natural) : Prop :=
  ∀ n, N n → x ≤ n
abbrev LowerBoundInductionSet := unnumbered_definition_p027_l023_o01

/-- One belongs to M, but a successor of a member of N does not, PDF 27, line 25. -/
theorem unnumbered_supporting_result_p027_l025_o01 (N : Natural → Prop) :
    LowerBoundInductionSet N 1 ∧ ∀ y, N y → ¬ LowerBoundInductionSet N (y + 1) := by
  constructor
  · intro n _
    exact theorem_24 n
  · intro y hy h
    have hle := h y hy
    simp only [le_iff_val, add_val, one_val] at hle
    omega
abbrev LowerBoundsContainOneButNotMemberSuccessors := unnumbered_supporting_result_p027_l025_o01

/-- A boundary of M exists by induction, PDF 27, line 31. -/
theorem unnumbered_supporting_result_p027_l031_o01 (N : Natural → Prop)
    (hne : ∃ y, N y) :
    ∃ m, LowerBoundInductionSet N m ∧ ¬ LowerBoundInductionSet N (m + 1) := by
  classical
  by_cases h : ∃ m, LowerBoundInductionSet N m ∧ ¬ LowerBoundInductionSet N (m + 1)
  · exact h
  · have all : ∀ x, LowerBoundInductionSet N x := by
      apply axiom_5 (LowerBoundInductionSet N)
        (LowerBoundsContainOneButNotMemberSuccessors N).1
      intro x hx
      by_cases hs : LowerBoundInductionSet N (x + 1)
      · exact hs
      · exact False.elim (h ⟨x, hx, hs⟩)
    obtain ⟨y, hy⟩ := hne
    exact False.elim ((LowerBoundsContainOneButNotMemberSuccessors N).2 y hy (all (y + 1)))
abbrev LowerBoundSetHasSuccessorBoundary := unnumbered_supporting_result_p027_l031_o01

/-- A boundary lower bound belongs to N, PDF 27, line 35. -/
theorem unnumbered_supporting_result_p027_l035_o01 (N : Natural → Prop)
    (m : Natural) (hm : LowerBoundInductionSet N m)
    (hs : ¬ LowerBoundInductionSet N (m + 1)) : N m ∧ ∀ n, N n → m ≤ n := by
  classical
  refine ⟨?_, hm⟩
  by_cases h : N m
  · exact h
  · apply False.elim
    apply hs
    intro n hn
    have hle := hm n hn
    have hneq : m ≠ n := fun heq => h (heq.symm ▸ hn)
    apply theorem_25
    simp only [lt_iff_val, le_iff_val, ne_eq, natural_eq_iff] at *
    omega
abbrev BoundaryLowerBoundBelongsToSet := unnumbered_supporting_result_p027_l035_o01

end Section3
namespace Section4

/-- The agreement set in Part A of Theorem 28, PDF 28, line 29. -/
def unnumbered_definition_p028_l029_o01 (a b : Natural → Natural)
    (y : Natural) : Prop := a y = b y
abbrev MultiplicationCandidateAgreementSet := unnumbered_definition_p028_l029_o01

/-- Uniqueness for a fixed first factor in Part A, PDF 28, line 18. -/
theorem unnumbered_supporting_result_p028_l018_o01 (x : Natural)
    (a b : Natural → Natural) (ha : a 1 = x) (hb : b 1 = x)
    (has : ∀ y, a (successor y) = a y + x)
    (hbs : ∀ y, b (successor y) = b y + x) : a = b := by
  funext y
  apply axiom_5 (MultiplicationCandidateAgreementSet a b) (ha.trans hb.symm) _ y
  intro z ih
  change a (successor z) = b (successor z)
  rw [has, hbs]
  exact congrArg (fun v => v + x) ih
abbrev FixedFirstFactorMultiplicationIsUnique := unnumbered_supporting_result_p028_l018_o01

/-- The existence induction set in Part B, PDF 29, line 9. -/
def unnumbered_definition_p029_l009_o01 (x : Natural) : Prop :=
  ∃ f : Natural → Natural, f 1 = x ∧ ∀ y, f (successor y) = f y + x
abbrev MultiplicationExistenceInductionSet := unnumbered_definition_p029_l009_o01

/-- The candidate for first factor one, PDF 29, line 16. -/
def unnumbered_definition_p029_l016_o01 (y : Natural) : Natural := y
abbrev MultiplicationBaseCandidate := unnumbered_definition_p029_l016_o01

/-- The construction for the successor of the first factor, PDF 29, line 27. -/
def unnumbered_definition_p029_l027_o01 (f : Natural → Natural)
    (y : Natural) : Natural := f y + y
abbrev MultiplicationSuccessorCandidate := unnumbered_definition_p029_l027_o01

/-- Verification of the base candidate, PDF 29, line 18. -/
theorem unnumbered_supporting_result_p029_l018_o01 :
    MultiplicationBaseCandidate 1 = 1 ∧ ∀ y,
      MultiplicationBaseCandidate (successor y) = MultiplicationBaseCandidate y + 1 :=
  ⟨rfl, fun _ => rfl⟩
abbrev MultiplicationBaseCandidateSatisfiesRecursion := unnumbered_supporting_result_p029_l018_o01

/-- Verification of the successor candidate, PDF 29, line 28. -/
theorem unnumbered_supporting_result_p029_l028_o01 (x : Natural)
    (f : Natural → Natural) (h1 : f 1 = x)
    (hs : ∀ y, f (successor y) = f y + x) :
    MultiplicationSuccessorCandidate f 1 = successor x ∧ ∀ y,
      MultiplicationSuccessorCandidate f (successor y) =
        MultiplicationSuccessorCandidate f y + successor x := by
  constructor
  · change f 1 + 1 = successor x
    rw [h1]
    rfl
  · intro y
    change f (successor y) + successor y = (f y + y) + successor x
    rw [hs]
    apply natural_ext
    simp only [add_val, successor_val]
    omega
abbrev MultiplicationSuccessorCandidateSatisfiesRecursion := unnumbered_supporting_result_p029_l028_o01

/-- Part B's existence conclusion, PDF 29, line 36. -/
theorem unnumbered_supporting_result_p029_l036_o01 (x : Natural) :
    MultiplicationExistenceInductionSet x := by
  apply axiom_5 MultiplicationExistenceInductionSet _ _ x
  · exact ⟨MultiplicationBaseCandidate, MultiplicationBaseCandidateSatisfiesRecursion⟩
  · rintro z ⟨f, h1, hs⟩
    exact ⟨MultiplicationSuccessorCandidate f,
      MultiplicationSuccessorCandidateSatisfiesRecursion z f h1 hs⟩
abbrev MultiplicationExistsForEachFirstFactor := unnumbered_supporting_result_p029_l036_o01

/-- Theorem 29's induction set, PDF 29, line 40. -/
def unnumbered_definition_p029_l040_o01 (y x : Natural) : Prop := x * y = y * x
abbrev MultiplicationCommutativityInductionSet := unnumbered_definition_p029_l040_o01

/-- Left unit equation explicitly used in Theorem 29, PDF 29, line 50. -/
theorem unnumbered_supporting_result_p029_l050_o01 (y : Natural) : 1 * y = y := by
  rw [theorem_29]
  exact multiplication_recursion.1 y
abbrev OneTimesIsIdentity := unnumbered_supporting_result_p029_l050_o01

/-- Left successor equation explicitly used in Theorem 29, PDF 30, line 9. -/
theorem unnumbered_supporting_result_p030_l009_o01 (x y : Natural) :
    successor x * y = x * y + y := by
  apply natural_ext
  exact Nat.succ_mul _ _
abbrev SuccessorTimesIsProductPlusRightFactor := unnumbered_supporting_result_p030_l009_o01

/-- Theorem 30's induction set, PDF 30, line 23. -/
def unnumbered_definition_p030_l023_o01 (x y z : Natural) : Prop :=
  x * (y + z) = x * y + x * z
abbrev MultiplicationDistributivityInductionSet := unnumbered_definition_p030_l023_o01

/-- Theorem 31's induction set, PDF 30, line 43. -/
def unnumbered_definition_p030_l043_o01 (x y z : Natural) : Prop :=
  (x * y) * z = x * (y * z)
abbrev MultiplicationAssociativityInductionSet := unnumbered_definition_p030_l043_o01

end Section4
end Landau.FoundationsOfAnalysis.ChapterI
