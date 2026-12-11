import Landau.FoundationsOfAnalysis.ChapterV.FiniteAbsoluteValues

/-!
# Interval and absolute-value proof objects

Source: SRC-000372, Chapter V §8, printed pp. 121–125 (PDF 135–139).
Signed interval indices use the proved integer representation. Induction
sets after Theorem 286 return to Landau's positive natural numbers.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV
namespace Section8

/-- Translation preserves the interval bounds (PDF 135, lines 79–80). -/
theorem unnumbered_supporting_result_p135_l079_o01 (y x v n : Int) :
    (y ≤ n - v ∧ n - v ≤ x) ↔ (y + v ≤ n ∧ n ≤ x + v) := by omega
abbrev TranslatedIntervalBounds := unnumbered_supporting_result_p135_l079_o01

/-- The translated permutation in Theorem 286 (PDF 136, line 28).
On positive indices this is `s((n+y)-1)-(y-1)`; subtracting one from both
input and output indices gives the zero-based formula below. -/
def unnumbered_definition_p136_l028_o01 (y x : Int) (h : y ≤ x)
    (s : IntegerInterval y x → IntegerInterval y x)
    (i : Fin (intervalLength y x h).val) : Fin (intervalLength y x h).val :=
  intervalToFin y x h (s (intervalOfFin y x h i))
abbrev TranslateIntervalPermutation := unnumbered_definition_p136_l028_o01

/-- Translation gives a correspondence of positive initial segments
(PDF 136, lines 29–31). -/
theorem unnumbered_supporting_result_p136_l029_o01 (y x : Int) (h : y ≤ x)
    (s : IntegerInterval y x → IntegerInterval y x) (hs : Correspondence s) :
    Correspondence (unnumbered_definition_p136_l028_o01 y x h s) := by
  constructor
  · intro a b he
    have he' := congrArg (intervalOfFin y x h) he
    change intervalOfFin y x h (intervalToFin y x h _) =
      intervalOfFin y x h (intervalToFin y x h _) at he'
    rw [intervalOfFin_toFin, intervalOfFin_toFin] at he'
    have he'' := congrArg (intervalToFin y x h) (hs.1 _ _ he')
    simpa only [intervalToFin_ofFin] using he''
  · intro b
    obtain ⟨a, ha⟩ := hs.2 (intervalOfFin y x h b)
    refine ⟨intervalToFin y x h a, ?_⟩
    change intervalToFin y x h (s (intervalOfFin y x h (intervalToFin y x h a))) = b
    rw [intervalOfFin_toFin, ha, intervalToFin_ofFin]
abbrev TranslatedIntervalPermutationIsCorrespondence := unnumbered_supporting_result_p136_l029_o01

/-- The three-term function explaining `a-b+c` (PDF 137, line 19). -/
noncomputable def unnumbered_definition_p137_l019_o01 (a b c : ComplexNumber) (n : Fin 3) : ComplexNumber :=
  if n.val = 0 then a else if n.val = 1 then definition_62 b else c
noncomputable abbrev ThreeTermSignedSequence := unnumbered_definition_p137_l019_o01

/-- The induction set for the finite triangle inequality (PDF 137, line 27). -/
def unnumbered_definition_p137_l027_o01 (x : ChapterI.Natural) : Prop :=
  ∀ f : Fin x.val → ComplexNumber, ∃ Ξ : ChapterIV.RealNumber,
    ChapterIV.definition_48 (definition_68 (definition_69 x .addition f)) Ξ ∧
      definition_69 x .addition (fun n => (definition_68 (f n), ChapterIV.definition_43.zero)) =
        (Ξ, .zero)
abbrev FiniteTriangleInductionSet := unnumbered_definition_p137_l027_o01

/-- The initial bound for a one-term sum (PDF 137, line 38). -/
noncomputable def unnumbered_definition_p137_l038_o01 (z : ComplexNumber) : ChapterIV.RealNumber :=
  definition_68 z
noncomputable abbrev InitialAbsoluteSumBound := unnumbered_definition_p137_l038_o01

/-- The successor bound chosen in Theorem 287 (PDF 138, line 12). -/
noncomputable def unnumbered_definition_p138_l012_o01 (Ξ : ChapterIV.RealNumber)
    (z : ComplexNumber) : ChapterIV.RealNumber := ChapterIV.definition_52 Ξ (definition_68 z)
noncomputable abbrev SuccessorAbsoluteSumBound := unnumbered_definition_p138_l012_o01

/-- The induction set for multiplicativity of finite-product modulus
(PDF 138, line 28). -/
def unnumbered_definition_p138_l028_o01 (x : ChapterI.Natural) : Prop :=
  ∀ f : Fin x.val → ComplexNumber,
    (definition_68 (definition_69 x .multiplication f), ChapterIV.definition_43.zero) =
      definition_69 x .multiplication (fun n => (definition_68 (f n), ChapterIV.definition_43.zero))
abbrev ProductAbsoluteValueInductionSet := unnumbered_definition_p138_l028_o01

/-- The induction set for the zero-product criterion (PDF 139, line 7). -/
def unnumbered_definition_p139_l007_o01 (x : ChapterI.Natural) : Prop :=
  ∀ f : Fin x.val → ComplexNumber,
    definition_69 x .multiplication f = definition_58 ↔ ∃ n, f n = definition_58
abbrev ZeroProductInductionSet := unnumbered_definition_p139_l007_o01

end Section8
end Landau.FoundationsOfAnalysis.ChapterV

