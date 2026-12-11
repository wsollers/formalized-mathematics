import Landau.FoundationsOfAnalysis.ChapterV.PowerLaws

/-!
# Induction sets for integer powers

Source: SRC-000372, Chapter V §9, printed pp. 127 and 130 (PDF 141, 144).
The induction variables are positive naturals; the fixed exponent in the
second construction is an arbitrary signed integer. Every power carries
the source domain condition, so zero to a nonpositive exponent is excluded.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV.Section9

/-- The positive-exponent induction set for powers of products
(PDF 141, line 19). -/
def unnumbered_definition_p141_l019_o01 (z w : ComplexNumber)
    (x : ChapterI.Natural) : Prop :=
  definition_71 (definition_63 z w) (x.val : Int) (Or.inl (by have := x.positive; omega)) =
    definition_63
      (definition_71 z (x.val : Int) (Or.inl (by have := x.positive; omega)))
      (definition_71 w (x.val : Int) (Or.inl (by have := x.positive; omega)))
abbrev ProductPowerInductionSet := unnumbered_definition_p141_l019_o01

/-- The positive outer-exponent induction set, with nonzero base and fixed
signed inner exponent (PDF 144, line 11). -/
def unnumbered_definition_p144_l011_o01 (z : ComplexNumber) (hz : z ≠ definition_58)
    (m : Int) (y : ChapterI.Natural) : Prop :=
  definition_71 (definition_71 z m (Or.inr hz)) (y.val : Int)
      (Or.inl (by have := y.positive; omega)) =
    definition_71 z (m * (y.val : Int)) (Or.inr hz)
abbrev NestedPowerInductionSet := unnumbered_definition_p144_l011_o01

end Landau.FoundationsOfAnalysis.ChapterV.Section9
