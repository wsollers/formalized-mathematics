import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiniteCofinite
import Landau.FoundationsOfAnalysis.ChapterIV.Dedekind

/-!
# The real chain

Section 1.3, printed 10-11 (PDF 24-25). The carrier is Landau's constructed
signed Dedekind-cut real numbers. The order laws and absence of a greatest
real are proved in that construction, rather than assumed as new axioms.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

open Landau.FoundationsOfAnalysis.ChapterIV

/-- The real carrier supplied by the repository's Dedekind-cut construction. -/
abbrev KaplanskyReal := RealNumber

def realPartialOrder : PartialOrderData KaplanskyReal where
  le := definition_48
  refl := fun _ => Or.inr rfl
  antisymm := by
    intro a b hab hba
    rcases hab with hab | hab
    · rcases hba with hba | hba
      · exact False.elim (real_lt_asymm hab hba)
      · exact hba.symm
    · exact hab
  trans := theorem_173

theorem realNumbersFormChain : chain realPartialOrder := by
  intro a b
  rcases (theorem_167 a b).1 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
abbrev RealNumbersFormChain := realNumbersFormChain

/-- Includes the empty subset; no enumeration or nonemptiness is needed. -/
theorem realSubsetsAreChains (S : SetOf KaplanskyReal) :
    chain (inducedPartialOrder realPartialOrder S) :=
  subsetInheritsChain realPartialOrder realNumbersFormChain S
abbrev RealSubsetsAreChains := realSubsetsAreChains

theorem realChainHasNoUpperBound :
    ¬ ∃ u, upperBound realPartialOrder (fun _ => True) u := by
  rintro ⟨u, hu⟩
  obtain ⟨v, hv⟩ := real_upper_exists u
  exact real_le_not_reverse_lt (hu v trivial) hv
abbrev RealChainHasNoUpperBound := realChainHasNoUpperBound

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
