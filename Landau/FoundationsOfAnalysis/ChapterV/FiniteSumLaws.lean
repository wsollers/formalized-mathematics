import Landau.FoundationsOfAnalysis.ChapterV.FiniteFolds

/-!
# Finite sum identities

Source: SRC-000372, Chapter V §8, printed pp. 115–117 (PDF 129–131).
The natural scalar is embedded through fractions, rational cuts, signed reals,
and finally a complex pair, preserving the preceding constructions.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def complexOfNatural (x : ChapterI.Natural) : ComplexNumber :=
  (.positive (ChapterIII.definition_41 (ChapterII.definition_26 x)), .zero)

theorem complexOfNatural_one : complexOfNatural 1 = definition_59 := rfl

theorem complexOfNatural_add (x y : ChapterI.Natural) :
    complexOfNatural (x + y) = definition_60 (complexOfNatural x) (complexOfNatural y) := by
  have hr : ChapterII.definition_26 (x + y) =
      ChapterII.definition_22 (ChapterII.definition_26 x) (ChapterII.definition_26 y) := by
    unfold ChapterII.definition_26
    rw [ChapterII.rational_add_ofFraction]
    exact (ChapterII.rational_eq_iff _ _).mpr (ChapterII.theorem_38 (ChapterII.theorem_112 x y).1)
  apply Prod.ext
  · change ChapterIV.definition_43.positive (ChapterIII.definition_37 _) =
      ChapterIV.definition_43.positive (ChapterIII.definition_34 _ _)
    rw [hr, ChapterIII.rationalCut_add]
    rfl
  · rfl

theorem complexOfNatural_successor (x : ChapterI.Natural) :
    complexOfNatural (ChapterI.successor x) = definition_60 (complexOfNatural x) definition_59 := by
  have hx : ChapterI.successor x = x + 1 := ChapterI.natural_ext (by simp)
  rw [hx, complexOfNatural_add, complexOfNatural_one]

theorem theorem_279 (x : ChapterI.Natural) (z : ComplexNumber) :
    definition_69 x .addition (fun _ => z) = definition_63 z (complexOfNatural x) := by
  apply ChapterI.axiom_5 (fun x => definition_69 x .addition (fun _ => z) =
    definition_63 z (complexOfNatural x))
  · rw [theorem_277, complexOfNatural_one, theorem_222]
  · intro n ih
    rw [theorem_278]
    change definition_60 (definition_69 n .addition (fun _ => z)) z = _
    rw [ih, complexOfNatural_successor, theorem_227, theorem_222]
abbrev FiniteSumOfConstantTerms := theorem_279

theorem theorem_280 (op : ArithmeticOperation)
    (f : Fin (ChapterI.successor 1).val → ComplexNumber) :
    definition_69 (ChapterI.successor 1) op f =
      arithmeticOperation op (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := rfl
abbrev FiniteSumOrProductOfTwoTerms := theorem_280

theorem arithmeticOperation_assoc (op : ArithmeticOperation) (a b c : ComplexNumber) :
    arithmeticOperation op (arithmeticOperation op a b) c =
      arithmeticOperation op a (arithmeticOperation op b c) := by
  cases op
  · exact theorem_211 a b c
  · exact theorem_226 a b c

theorem arithmeticOperation_comm (op : ArithmeticOperation) (a b : ComplexNumber) :
    arithmeticOperation op a b = arithmeticOperation op b a := by
  cases op
  · exact theorem_209 a b
  · exact theorem_220 a b

noncomputable def foldNatural (op : ArithmeticOperation) (f : Nat → ComplexNumber) : Nat → ComplexNumber
  | 0 => f 0
  | n + 1 => arithmeticOperation op (foldNatural op f n) (f (n + 1))

theorem prefixFold_eq_foldNatural {size : Nat} (op : ArithmeticOperation)
    (f : Fin size → ComplexNumber) (F : Nat → ComplexNumber)
    (h : ∀ i, f i = F i.val) (n : Nat) (hn : n < size) :
    prefixFold op f n hn = foldNatural op F n := by
  induction n with
  | zero => exact h ⟨0, hn⟩
  | succ n ih => simp only [prefixFold, foldNatural, ih, h]

theorem finiteFold_eq_foldNatural (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin x.val → ComplexNumber) (F : Nat → ComplexNumber)
    (h : ∀ i, f i = F i.val) : definition_69 x op f = foldNatural op F (x.val - 1) :=
  prefixFold_eq_foldNatural op f F h _ _

theorem foldNatural_split (op : ArithmeticOperation) (F : Nat → ComplexNumber)
    (a b : Nat) (ha : 0 < a) :
    foldNatural op F (a + b) = arithmeticOperation op (foldNatural op F (a - 1))
      (foldNatural op (fun n => F (a + n)) b) := by
  induction b with
  | zero =>
    have he : a = (a - 1) + 1 := by omega
    simp only [Nat.add_zero, foldNatural]
    rw [he]
    rfl
  | succ b ih =>
    change arithmeticOperation op (foldNatural op F (a + b)) (F (a + b + 1)) =
      arithmeticOperation op (foldNatural op F (a - 1))
        (arithmeticOperation op (foldNatural op (fun n => F (a + n)) b) (F (a + b + 1)))
    rw [ih, arithmeticOperation_assoc]

def firstSequence (x y : ChapterI.Natural) (f : Fin (x + y).val → ComplexNumber) :
    Fin x.val → ComplexNumber :=
  fun n => f ⟨n.val, by have := n.isLt; change n.val < x.val + y.val; omega⟩

def lastSequence (x y : ChapterI.Natural) (f : Fin (x + y).val → ComplexNumber) :
    Fin y.val → ComplexNumber :=
  fun n => f ⟨x.val + n.val, by have := n.isLt; change x.val + n.val < x.val + y.val; omega⟩

theorem theorem_281 (x y : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin (x + y).val → ComplexNumber) :
    definition_69 (x + y) op f = arithmeticOperation op
      (definition_69 x op (firstSequence x y f)) (definition_69 y op (lastSequence x y f)) := by
  let F (n : Nat) := if h : n < (x + y).val then f ⟨n, h⟩ else definition_58
  have hf (i : Fin (x + y).val) : f i = F i.val := by simp only [F, dif_pos i.isLt]
  have hfirst (i : Fin x.val) : firstSequence x y f i = F i.val := hf _
  have hlast (i : Fin y.val) : lastSequence x y f i = F (x.val + i.val) := hf _
  rw [finiteFold_eq_foldNatural _ _ _ F hf,
    finiteFold_eq_foldNatural _ _ _ F hfirst,
    finiteFold_eq_foldNatural _ _ _ (fun n => F (x.val + n)) hlast]
  have he : (x + y).val - 1 = x.val + (y.val - 1) := by
    have := y.positive
    change x.val + y.val - 1 = x.val + (y.val - 1)
    omega
  rw [he]
  exact foldNatural_split op F x.val (y.val - 1) x.positive
abbrev FiniteSumOrProductSplitsAtAnIndex := theorem_281

theorem arithmeticOperation_interchange (op : ArithmeticOperation) (a b c d : ComplexNumber) :
    arithmeticOperation op (arithmeticOperation op a b) (arithmeticOperation op c d) =
      arithmeticOperation op (arithmeticOperation op a c) (arithmeticOperation op b d) := by
  rw [arithmeticOperation_assoc, ← arithmeticOperation_assoc op b c d,
    arithmeticOperation_comm op b c, arithmeticOperation_assoc,
    ← arithmeticOperation_assoc]

theorem prefixFold_combine {size : Nat} (op : ArithmeticOperation)
    (f g : Fin size → ComplexNumber) (n : Nat) (hn : n < size) :
    prefixFold op (fun i => arithmeticOperation op (f i) (g i)) n hn =
      arithmeticOperation op (prefixFold op f n hn) (prefixFold op g n hn) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixFold]
    rw [ih (by omega), arithmeticOperation_interchange]

theorem theorem_282 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f g : Fin x.val → ComplexNumber) :
    definition_69 x op (fun n => arithmeticOperation op (f n) (g n)) =
      arithmeticOperation op (definition_69 x op f) (definition_69 x op g) :=
  prefixFold_combine op f g _ _
abbrev FiniteSumsOrProductsCombineTermwise := theorem_282

namespace Section8

/-- Four-term rearrangement used in the proof of Theorem 282 (PDF 131, lines 6–7). -/
theorem unnumbered_supporting_result_p131_l006_o01 (op : ArithmeticOperation)
    (a b c d : ComplexNumber) :
    arithmeticOperation op (arithmeticOperation op a b) (arithmeticOperation op c d) =
      arithmeticOperation op (arithmeticOperation op a c) (arithmeticOperation op b d) :=
  arithmeticOperation_interchange op a b c d
abbrev FourTermSumOrProductInterchange := unnumbered_supporting_result_p131_l006_o01

end Section8

end Landau.FoundationsOfAnalysis.ChapterV
