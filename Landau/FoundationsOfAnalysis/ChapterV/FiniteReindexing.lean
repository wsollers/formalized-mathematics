import Landau.FoundationsOfAnalysis.ChapterV.FiniteSumLaws
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise

/-!
# Invariance under finite correspondences

Source: SRC-000372, Chapter V §8, printed pp. 117–120 (PDF 131–134).
The index correspondence is an actual bijection. Lean's finite lists are used
to prove the permutation law, with a separate proof identifying their fold
with Definition 69 on nonempty positive index domains.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def arithmeticIdentity : ArithmeticOperation → ComplexNumber
  | .addition => definition_58
  | .multiplication => definition_59

theorem arithmeticIdentity_left (op : ArithmeticOperation) (z : ComplexNumber) :
    arithmeticOperation op (arithmeticIdentity op) z = z := by
  rw [arithmeticOperation_comm]
  cases op
  · exact theorem_210 z
  · exact theorem_222 z

theorem listFold_eq_prefixFold (op : ArithmeticOperation) (n : Nat)
    (f : Fin (n + 1) → ComplexNumber) :
    (List.ofFn f).foldl (arithmeticOperation op) (arithmeticIdentity op) =
      prefixFold op f n (by omega) := by
  induction n with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
      arithmeticIdentity_left, prefixFold]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ_last, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    change arithmeticOperation op (prefixFold op (restrictSequence ⟨n + 1, by omega⟩ f) n _) _ =
      arithmeticOperation op (prefixFold op f n _) _
    have he := prefixFold_restrict ⟨n + 1, by omega⟩ op f n (by change n < n + 1; omega)
    exact congrArg (fun z => arithmeticOperation op z (f ⟨n + 1, by omega⟩)) he.symm

theorem finiteFold_eq_listFold (x : ChapterI.Natural) (op : ArithmeticOperation)
    (f : Fin x.val → ComplexNumber) :
    definition_69 x op f = (List.ofFn f).foldl (arithmeticOperation op) (arithmeticIdentity op) := by
  rcases x with ⟨n, hn⟩
  cases n with
  | zero => omega
  | succ n => exact (listFold_eq_prefixFold op n f).symm

theorem injective_indices_nodup {n : Nat} (s : Fin n → Fin n)
    (hs : ∀ a b, s a = s b → a = b) : (List.ofFn s).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  simp only [List.getElem_ofFn] at he
  have he' := congrArg Fin.val (hs _ _ he)
  change i = j at he'
  omega

theorem bijective_indices_perm {n : Nat} (s : Fin n → Fin n)
    (hs : Section8.Correspondence s) : (List.ofFn s).Perm (List.ofFn (fun i : Fin n => i)) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₁ : a ∈ List.ofFn s := List.mem_ofFn.mpr (hs.2 a)
  have h₂ : a ∈ List.ofFn (fun i : Fin n => i) := List.mem_ofFn.mpr ⟨a, rfl⟩
  rw [(injective_indices_nodup s hs.1).count,
    (injective_indices_nodup (fun i : Fin n => i) (fun _ _ h => h)).count,
    if_pos h₁, if_pos h₂]

theorem theorem_283 (x : ChapterI.Natural) (op : ArithmeticOperation)
    (s : Fin x.val → Fin x.val) (hs : Section8.Correspondence s)
    (f : Fin x.val → ComplexNumber) :
    definition_69 x op (fun n => f (s n)) = definition_69 x op f := by
  have hp := (bijective_indices_perm s hs).map f
  simp only [List.map_ofFn] at hp
  rw [finiteFold_eq_listFold, finiteFold_eq_listFold]
  apply hp.foldl_eq'
  intro a _ b _ c
  rw [arithmeticOperation_assoc, arithmeticOperation_comm op a b,
    ← arithmeticOperation_assoc]
abbrev FiniteSumsAndProductsAreInvariantUnderBijections := theorem_283

namespace Section8

/-- The abbreviation introduced in the proof of Theorem 283, PDF 131, line 44. -/
def unnumbered_definition_p131_l044_o01 (x : ChapterI.Natural)
    (s : Fin x.val → Fin x.val) (f : Fin x.val → ComplexNumber) : Fin x.val → ComplexNumber :=
  fun n => f (s n)
abbrev ReindexedComplexSequence := unnumbered_definition_p131_l044_o01

end Section8

end Landau.FoundationsOfAnalysis.ChapterV
