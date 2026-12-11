import Landau.FoundationsOfAnalysis.ChapterV.FiniteCorrespondence

/-!
# Finite sums and products

Source: SRC-000372, Chapter V §8, printed pp. 113–115 (PDF 127–129).
The book's neutral operation symbol has exactly two interpretations. The
parameter below records that choice. A sequence indexed by `Fin x.val` has
precisely Landau's domain `1, …, x`: its index `i` means `i + 1`. The inverse
maps and their laws are proved in `FiniteCorrespondence`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

inductive ArithmeticOperation where
  | addition
  | multiplication

noncomputable def arithmeticOperation : ArithmeticOperation → ComplexNumber → ComplexNumber → ComplexNumber
  | .addition => definition_60
  | .multiplication => definition_63

noncomputable def prefixFold {size : Nat} (op : ArithmeticOperation) (f : Fin size → ComplexNumber) :
    (n : Nat) → n < size → ComplexNumber
  | 0, h => f ⟨0, h⟩
  | n + 1, h => arithmeticOperation op (prefixFold op f n (by omega)) (f ⟨n + 1, h⟩)

noncomputable def partialFolds (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin x.val → ComplexNumber) (n : Fin x.val) : ComplexNumber :=
  prefixFold op f n.val n.isLt

theorem theorem_275 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin x.val → ComplexNumber) :
    UniqueExists (fun g : Fin x.val → ComplexNumber =>
      g ⟨0, x.positive⟩ = f ⟨0, x.positive⟩ ∧
      ∀ (n : Nat) (hn : n + 1 < x.val),
        g ⟨n + 1, hn⟩ = arithmeticOperation op (g ⟨n, by omega⟩) (f ⟨n + 1, hn⟩)) := by
  refine ⟨partialFolds x op f, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro g hg
  have eqn : ∀ (n : Nat) (hn : n < x.val), g ⟨n, hn⟩ = prefixFold op f n hn := by
    intro n
    induction n with
    | zero => intro hn; exact hg.1
    | succ n ih =>
      intro hn
      rw [hg.2 n hn, ih]
      rfl
  funext n
  exact eqn n.val n.isLt
abbrev FinitePartialSumsAndProductsExistUniquely := theorem_275

def restrictSequence (x : ChapterI.Natural)
    (f : Fin (ChapterI.successor x).val → ComplexNumber) : Fin x.val → ComplexNumber :=
  fun n => f ⟨n.val, by have := n.isLt; change n.val < x.val + 1; omega⟩

theorem prefixFold_restrict (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin (ChapterI.successor x).val → ComplexNumber) (n : Nat) (hn : n < x.val) :
    prefixFold op f n (by change n < x.val + 1; omega) =
      prefixFold op (restrictSequence x f) n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixFold, restrictSequence]
    rw [ih (by omega)]

theorem theorem_276 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin (ChapterI.successor x).val → ComplexNumber) :
    partialFolds (ChapterI.successor x) op f ⟨x.val, by change x.val < x.val + 1; omega⟩ =
      arithmeticOperation op
        (partialFolds x op (restrictSequence x f) ⟨x.val - 1, by have := x.positive; omega⟩)
        (f ⟨x.val, by change x.val < x.val + 1; omega⟩) := by
  have hx : x.val = (x.val - 1) + 1 := by have := x.positive; omega
  have hstep : prefixFold op f (x.val - 1 + 1) (by change x.val - 1 + 1 < x.val + 1; omega) =
      arithmeticOperation op (prefixFold op f (x.val - 1) (by change x.val - 1 < x.val + 1; omega))
        (f ⟨x.val - 1 + 1, by change x.val - 1 + 1 < x.val + 1; omega⟩) := rfl
  simp only [← hx] at hstep
  rw [prefixFold_restrict x op f (x.val - 1) (by have := x.positive; omega)] at hstep
  exact hstep
abbrev FinitePartialFoldSuccessor := theorem_276

noncomputable def definition_69 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin x.val → ComplexNumber) : ComplexNumber :=
  partialFolds x op f ⟨x.val - 1, by have := x.positive; omega⟩
noncomputable abbrev FiniteSumOrProduct := definition_69

theorem theorem_277 (op : ArithmeticOperation) (f : Fin (1 : ChapterI.Natural).val → ComplexNumber) :
    definition_69 1 op f = f ⟨0, by decide⟩ := rfl
abbrev FiniteSumOrProductOfOneTerm := theorem_277

theorem theorem_278 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin (ChapterI.successor x).val → ComplexNumber) :
    definition_69 (ChapterI.successor x) op f =
      arithmeticOperation op (definition_69 x op (restrictSequence x f))
        (f ⟨x.val, by change x.val < x.val + 1; omega⟩) :=
  theorem_276 x op f
abbrev FiniteSumOrProductSuccessor := theorem_278

namespace Section8

/-- The neutral operation symbol, printed p. 113 (PDF 127, line 9). -/
noncomputable def unnumbered_convention_p127_l009_o01 := arithmeticOperation
noncomputable abbrev SumOrProductOperation := unnumbered_convention_p127_l009_o01

/-- The neutral fold symbol, printed p. 113 (PDF 127, line 12). -/
noncomputable def unnumbered_convention_p127_l012_o01 := definition_69
noncomputable abbrev SumOrProductFold := unnumbered_convention_p127_l012_o01

/-- Here a defined function has complex values, printed p. 113 (PDF 127, line 14). -/
def unnumbered_convention_p127_l014_o01 (x : ChapterI.Natural) := Fin x.val → ComplexNumber
abbrev ComplexValuedFunction := unnumbered_convention_p127_l014_o01

end Section8

end Landau.FoundationsOfAnalysis.ChapterV

