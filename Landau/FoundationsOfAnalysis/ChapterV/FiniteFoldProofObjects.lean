import Landau.FoundationsOfAnalysis.ChapterV.FiniteSumLaws

/-!
# Proof objects for finite correspondences and folds

Source: SRC-000372, Chapter V §8, printed pp. 112–115 (PDF 126–129).
Induction sets are predicates on positive naturals. Bounded function indices
use the established equivalence between `Fin x.val` and `1, …, x`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV
namespace Section8

/-- The induction set in the proof of Theorem 274 (PDF 126, line 17). -/
def unnumbered_definition_p126_l017_o01 (x : ChapterI.Natural) : Prop :=
  ∀ y : ChapterI.Natural, x < y →
    ¬ ∃ f : InitialSegment x → InitialSegment y, Correspondence f
abbrev FiniteCorrespondenceInductionSet := unnumbered_definition_p126_l017_o01

/-- The uniqueness induction set includes every positive index beyond `x`.
Inside the bounded domain it records equality of the two candidate folds.
Source: PDF 127, lines 33–37. -/
def unnumbered_definition_p127_l033_o01 (x : ChapterI.Natural)
    (g h : Fin x.val → ComplexNumber) (n : ChapterI.Natural) : Prop :=
  ∀ hn : n ≤ x, g (segmentToFin x ⟨n, hn⟩) = h (segmentToFin x ⟨n, hn⟩)
abbrev PartialFoldUniquenessInductionSet := unnumbered_definition_p127_l033_o01

/-- The existence induction set, with the neutral operation fixed throughout
the induction (PDF 128, line 12). -/
def unnumbered_definition_p128_l012_o01 (op : ArithmeticOperation)
    (x : ChapterI.Natural) : Prop :=
  ∀ f : Fin x.val → ComplexNumber, ∃ g : Fin x.val → ComplexNumber,
    g ⟨0, x.positive⟩ = f ⟨0, x.positive⟩ ∧
    ∀ (n : Nat) (hn : n + 1 < x.val),
      g ⟨n + 1, hn⟩ = arithmeticOperation op (g ⟨n, by omega⟩) (f ⟨n + 1, hn⟩)
abbrev PartialFoldExistenceInductionSet := unnumbered_definition_p128_l012_o01

/-- Landau's piecewise extension of `g_x` to `g_(x+1)` (PDF 128, line 26).
The new endpoint has zero-based index `x.val`; earlier values are preserved. -/
noncomputable def unnumbered_definition_p128_l026_o01 (x : ChapterI.Natural)
    (op : ArithmeticOperation) (f : Fin (ChapterI.successor x).val → ComplexNumber)
    (g : Fin x.val → ComplexNumber) (n : Fin (ChapterI.successor x).val) : ComplexNumber :=
  if hn : n.val < x.val then g ⟨n.val, hn⟩ else
    arithmeticOperation op (g ⟨x.val - 1, by have := x.positive; omega⟩)
      (f ⟨x.val, by change x.val < x.val + 1; omega⟩)
noncomputable abbrev ExtendPartialFold := unnumbered_definition_p128_l026_o01

/-- The constructed extension satisfies the required recursion (PDF 128,
lines 31–49), assuming that the previous partial fold does. -/
theorem unnumbered_supporting_result_p128_l031_o01 (x : ChapterI.Natural)
    (op : ArithmeticOperation) (f : Fin (ChapterI.successor x).val → ComplexNumber)
    (g : Fin x.val → ComplexNumber)
    (hbase : g ⟨0, x.positive⟩ = restrictSequence x f ⟨0, x.positive⟩)
    (hstep : ∀ (n : Nat) (hn : n + 1 < x.val),
      g ⟨n + 1, hn⟩ = arithmeticOperation op (g ⟨n, by omega⟩)
        (restrictSequence x f ⟨n + 1, hn⟩)) :
    let G := unnumbered_definition_p128_l026_o01 x op f g
    G ⟨0, by change 0 < x.val + 1; omega⟩ = f ⟨0, by change 0 < x.val + 1; omega⟩ ∧
      ∀ (n : Nat) (hn : n + 1 < (ChapterI.successor x).val),
        G ⟨n + 1, hn⟩ = arithmeticOperation op (G ⟨n, by omega⟩) (f ⟨n + 1, hn⟩) := by
  dsimp only
  constructor
  · simpa only [unnumbered_definition_p128_l026_o01, dif_pos x.positive,
      restrictSequence] using hbase
  · intro n hn
    change n + 1 < x.val + 1 at hn
    have hnx : n < x.val := by omega
    by_cases hnext : n + 1 < x.val
    · simpa only [unnumbered_definition_p128_l026_o01, dif_pos hnext,
        dif_pos hnx, restrictSequence] using hstep n hnext
    · have he : n + 1 = x.val := by omega
      have hp : n = x.val - 1 := by omega
      simp only [unnumbered_definition_p128_l026_o01, dif_neg hnext, dif_pos hnx]
      congr 2 <;> apply Fin.ext <;> simp_all
abbrev ExtendedPartialFoldSatisfiesRecursion := unnumbered_supporting_result_p128_l031_o01

/-- The induction set for the sum of a fixed complex constant (PDF 129, line 53). -/
def unnumbered_definition_p129_l053_o01 (z : ComplexNumber) (x : ChapterI.Natural) : Prop :=
  definition_69 x .addition (fun _ => z) = definition_63 z (complexOfNatural x)
abbrev ConstantSumInductionSet := unnumbered_definition_p129_l053_o01

end Section8
end Landau.FoundationsOfAnalysis.ChapterV
