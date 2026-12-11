import Landau.FoundationsOfAnalysis.ChapterV.IntegerIndices

/-!
# Finite sums and products on signed integer intervals

Source: SRC-000372, Chapter V §8, printed pp. 120–122 (PDF 134–136).
`IntegerIndices` proves that the coordinates below represent exactly Landau's
signed integers, preserving order, addition and negation. All source intervals
are nonempty. Their finite sequence index `i` represents `y + i`, which is
Landau's `(n + y) - 1` after the established conversion `n = i + 1`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def IntegerInterval (y x : Int) := {n : Int // y ≤ n ∧ n ≤ x}

def intervalLength (y x : Int) (h : y ≤ x) : ChapterI.Natural :=
  ⟨(x + 1 - y).toNat, by omega⟩

def intervalOfFin (y x : Int) (h : y ≤ x) (i : Fin (intervalLength y x h).val) :
    IntegerInterval y x :=
  ⟨y + (i.val : Int), by
    have hi : i.val < (x + 1 - y).toNat := i.isLt
    constructor <;> omega⟩

def intervalToFin (y x : Int) (h : y ≤ x) (n : IntegerInterval y x) :
    Fin (intervalLength y x h).val :=
  ⟨(n.val - y).toNat, by have := n.property; change _ < (x + 1 - y).toNat; omega⟩

theorem intervalOfFin_toFin (y x : Int) (h : y ≤ x) (n : IntegerInterval y x) :
    intervalOfFin y x h (intervalToFin y x h n) = n := by
  apply Subtype.ext
  change y + ((n.val - y).toNat : Int) = n.val
  have := n.property
  omega

theorem intervalToFin_ofFin (y x : Int) (h : y ≤ x) (i : Fin (intervalLength y x h).val) :
    intervalToFin y x h (intervalOfFin y x h i) = i := by
  apply Fin.ext
  change (y + (i.val : Int) - y).toNat = i.val
  omega

noncomputable def definition_70 (y x : Int) (h : y ≤ x) (op : ArithmeticOperation)
    (f : IntegerInterval y x → ComplexNumber) : ComplexNumber :=
  definition_69 (intervalLength y x h) op (fun i => f (intervalOfFin y x h i))
noncomputable abbrev FiniteSumOrProductOnIntegerInterval := definition_70

theorem intervalFold_eq_foldNatural (y x : Int) (h : y ≤ x) (op : ArithmeticOperation)
    (f : IntegerInterval y x → ComplexNumber) (F : Int → ComplexNumber)
    (hf : ∀ n, f n = F n.val) :
    definition_70 y x h op f = foldNatural op (fun n => F (y + (n : Int))) (x - y).toNat := by
  unfold definition_70
  rw [finiteFold_eq_foldNatural _ _ _ (fun n => F (y + (n : Int))) (fun i => hf _)]
  have he : (intervalLength y x h).val - 1 = (x - y).toNat := by
    change (x + 1 - y).toNat - 1 = (x - y).toNat
    omega
  rw [he]

def restrictInterval {y x : Int} (a b : Int) (ha : y ≤ a) (hb : b ≤ x)
    (f : IntegerInterval y x → ComplexNumber) : IntegerInterval a b → ComplexNumber :=
  fun n => f ⟨n.val, by have := n.property; constructor <;> omega⟩

theorem theorem_284 (y u x : Int) (hyu : y ≤ u) (hux : u < x) (op : ArithmeticOperation)
    (f : IntegerInterval y x → ComplexNumber) :
    definition_70 y x (by omega) op f = arithmeticOperation op
      (definition_70 y u hyu op (restrictInterval y u (by omega) (by omega) f))
      (definition_70 (u + 1) x (by omega) op (restrictInterval (u + 1) x (by omega) (by omega) f)) := by
  let F (n : Int) := if h : y ≤ n ∧ n ≤ x then f ⟨n, h⟩ else definition_58
  have hf (n : IntegerInterval y x) : f n = F n.val := by simp only [F, dif_pos n.property]; rfl
  rw [intervalFold_eq_foldNatural _ _ _ _ _ F hf,
    intervalFold_eq_foldNatural y u hyu op (restrictInterval y u (by omega) (by omega) f) F (fun n => hf _),
    intervalFold_eq_foldNatural (u + 1) x (by omega) op
      (restrictInterval (u + 1) x (by omega) (by omega) f) F (fun n => hf _)]
  have he : (x - y).toNat = (u + 1 - y).toNat + (x - (u + 1)).toNat := by omega
  rw [he, foldNatural_split _ _ _ _ (by omega)]
  have ha : (u + 1 - y).toNat - 1 = (u - y).toNat := by omega
  rw [ha]
  have ht : (fun n : Nat => F (y + ((u + 1 - y).toNat + n : Nat))) =
      (fun n : Nat => F (u + 1 + (n : Int))) := by
    funext n
    congr 1
    omega
  rw [ht]
abbrev IntegerIntervalSumOrProductSplitsAtAnIndex := theorem_284

def translateIntervalBack (y x v : Int) (n : IntegerInterval (y + v) (x + v)) :
    IntegerInterval y x :=
  ⟨n.val - v, by have := n.property; constructor <;> omega⟩

theorem theorem_285 (y x v : Int) (h : y ≤ x) (op : ArithmeticOperation)
    (f : IntegerInterval y x → ComplexNumber) :
    definition_70 y x h op f =
      definition_70 (y + v) (x + v) (by omega) op (fun n => f (translateIntervalBack y x v n)) := by
  let F (n : Int) := if h : y ≤ n ∧ n ≤ x then f ⟨n, h⟩ else definition_58
  have hf (n : IntegerInterval y x) : f n = F n.val := by simp only [F, dif_pos n.property]; rfl
  rw [intervalFold_eq_foldNatural _ _ _ _ _ F hf,
    intervalFold_eq_foldNatural _ _ _ _ _ (fun n => F (n - v)) (fun n => hf _)]
  have he : x + v - (y + v) = x - y := by omega
  rw [he]
  have ht : (fun n : Nat => F (y + v + (n : Int) - v)) = (fun n : Nat => F (y + (n : Int))) := by
    funext n
    congr 1
    omega
  rw [ht]
abbrev IntegerIntervalSumOrProductIsTranslationInvariant := theorem_285

theorem theorem_286 (y x : Int) (h : y ≤ x) (op : ArithmeticOperation)
    (s : IntegerInterval y x → IntegerInterval y x) (hs : Section8.Correspondence s)
    (f : IntegerInterval y x → ComplexNumber) :
    definition_70 y x h op (fun n => f (s n)) = definition_70 y x h op f := by
  let t (i : Fin (intervalLength y x h).val) := intervalToFin y x h (s (intervalOfFin y x h i))
  have ht : Section8.Correspondence t := by
    constructor
    · intro a b he
      have he' := congrArg (intervalOfFin y x h) he
      change intervalOfFin y x h (intervalToFin y x h _) = intervalOfFin y x h (intervalToFin y x h _) at he'
      rw [intervalOfFin_toFin, intervalOfFin_toFin] at he'
      have he'' := congrArg (intervalToFin y x h) (hs.1 _ _ he')
      simpa only [intervalToFin_ofFin] using he''
    · intro b
      rcases hs.2 (intervalOfFin y x h b) with ⟨a, ha⟩
      refine ⟨intervalToFin y x h a, ?_⟩
      change intervalToFin y x h (s (intervalOfFin y x h (intervalToFin y x h a))) = b
      rw [intervalOfFin_toFin, ha, intervalToFin_ofFin]
  have he := theorem_283 (intervalLength y x h) op t ht (fun i => f (intervalOfFin y x h i))
  simp only [t, intervalOfFin_toFin] at he
  exact he
abbrev IntegerIntervalSumsAndProductsAreInvariantUnderBijections := theorem_286

namespace Section8

/-- The signed endpoint convention, printed p. 120 (PDF 134, lines 42–45). -/
def unnumbered_convention_p134_l042_o01 := Int
abbrev SignedIntegerEndpoints := unnumbered_convention_p134_l042_o01

/-- Both bounds noted after Definition 70, printed p. 120 (PDF 134, lines 66–67). -/
theorem unnumbered_supporting_result_p134_l066_o01 (y x : Int) (h : y ≤ x) :
    y < x + 1 ∧ ∀ n : Int, 1 ≤ n → n ≤ (x + 1) - y →
      y ≤ (n + y) - 1 ∧ (n + y) - 1 ≤ x := by
  constructor
  · omega
  · intro n hn hn'
    constructor <;> omega
abbrev ShiftedIndexBounds := unnumbered_supporting_result_p134_l066_o01

/-- Agreement for the lower endpoint one, printed p. 120 (PDF 134, lines 69–70).
The displayed functions are restricted to the indicated finite domains. -/
theorem unnumbered_supporting_result_p134_l069_o01 (x : ChapterI.Natural)
    (op : ArithmeticOperation) (F : Int → ComplexNumber) :
    definition_70 1 (x.val : Int) (by have := x.positive; omega) op (fun n => F n.val) =
      definition_69 x op (fun i => F ((i.val : Int) + 1)) := by
  rw [intervalFold_eq_foldNatural _ _ _ _ _ F (fun _ => rfl),
    finiteFold_eq_foldNatural _ _ _ (fun n => F (1 + (n : Int)))
      (fun i => congrArg F (by omega))]
  have he : ((x.val : Int) - 1).toNat = x.val - 1 := by omega
  rw [he]
abbrev FoldDefinitionsAgree := unnumbered_supporting_result_p134_l069_o01

end Section8

end Landau.FoundationsOfAnalysis.ChapterV
