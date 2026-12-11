import Landau.FoundationsOfAnalysis.ChapterIV.Dedekind

/-!
# Classes and boundaries in Dedekind's construction

SRC-000372, Chapter IV §5, printed pp. 89–91 (PDF 103–105).
A division is represented by its first-class predicate; the second class is
its complement. The rational lower class below literally removes a possible
greatest rational member, and is proved equivalent to the implementation's
union of positive cuts. Reflection exchanges the classes and negates numbers.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV.Section5

/-- First division in the preliminary remark: the boundary belongs to the first class. -/
def unnumbered_definition_p103_l023_o01 (Ξ Η : RealNumber) : Prop := definition_48 Η Ξ
abbrev DedekindClosedFirstClass := unnumbered_definition_p103_l023_o01

/-- Second division: the boundary belongs to the second class. -/
def unnumbered_definition_p103_l024_o01 (Ξ Η : RealNumber) : Prop := definition_46 Η Ξ
abbrev DedekindOpenFirstClass := unnumbered_definition_p103_l024_o01

/-- Positive rational first-class members other than a possible greatest one. -/
def unnumbered_definition_p103_l048_o01 (A : RealNumber → Prop) (X : ChapterII.Rational) : Prop :=
  A (.positive (ChapterIII.definition_41 X)) ∧
    ∃ Y : ChapterII.Rational, A (.positive (ChapterIII.definition_41 Y)) ∧ ChapterII.definition_19 X Y
abbrev DedekindConstructionLowerClass := unnumbered_definition_p103_l048_o01

/-- All remaining positive rationals, including the removed greatest member. -/
def unnumbered_definition_p103_l052_o01 (A : RealNumber → Prop) (X : ChapterII.Rational) : Prop :=
  ¬DedekindConstructionLowerClass A X
abbrev DedekindConstructionUpperClass := unnumbered_definition_p103_l052_o01

/-- The positive real named Ξ after the cut construction. -/
def unnumbered_definition_p104_l031_o01 (A : RealNumber → Prop) (hA : RealPartition A)
    (hp : ∃ ξ : ChapterIII.Cut, A (.positive ξ)) : RealNumber :=
  .positive ⟨DedekindConstructionLowerClass A, DedekindPositiveRationalLowerClassFormsCut A hA hp⟩
abbrev ConstructedPositiveDedekindBoundary := unnumbered_definition_p104_l031_o01

/-- The constructed positive real has precisely the required boundary property. -/
theorem unnumbered_supporting_result_p104_l032_o01 (A : RealNumber → Prop)
    (hA : RealPartition A) (hp : ∃ ξ : ChapterIII.Cut, A (.positive ξ)) :
    RealPartitionBoundary A (ConstructedPositiveDedekindBoundary A hA hp) := by
  have he : ConstructedPositiveDedekindBoundary A hA hp =
      .positive (positivePartitionCut A hA hp) := by
    apply congrArg definition_43.positive
    apply Subtype.ext
    funext X
    exact propext (partitionLowerUnion_iff A hA X).symm
  rw [he]
  exact positive_partition_boundary A hA hp
abbrev ConstructedPositiveRealIsDedekindBoundary := unnumbered_supporting_result_p104_l032_o01

/-- A real belongs to the reflected first class when its negative was in the second. -/
def unnumbered_definition_p105_l018_o01 (A : RealNumber → Prop) (Η : RealNumber) : Prop :=
  ¬A (definition_53 Η)
abbrev ReflectedDedekindFirstClass := unnumbered_definition_p105_l018_o01

/-- The reflected classes are nonempty and remain strictly separated. -/
theorem unnumbered_supporting_result_p105_l024_o01 (A : RealNumber → Prop)
    (hA : RealPartition A) : RealPartition (ReflectedDedekindFirstClass A) :=
  reflected_real_partition A hA
abbrev ReflectedClassesFormDedekindPartition := unnumbered_supporting_result_p105_l024_o01

/-- The boundary of the original division is the negative of the reflected boundary. -/
def unnumbered_definition_p105_l048_o01 (Ξ₁ : RealNumber) : RealNumber := definition_53 Ξ₁
abbrev ReflectedDedekindBoundary := unnumbered_definition_p105_l048_o01

/-- The reflected boundary transfers both strict class-membership conditions. -/
theorem unnumbered_supporting_result_p105_l055_o01 (A : RealNumber → Prop) (Ξ₁ : RealNumber)
    (h : RealPartitionBoundary (ReflectedDedekindFirstClass A) Ξ₁) :
    RealPartitionBoundary A (ReflectedDedekindBoundary Ξ₁) := by
  classical
  constructor
  · intro Η hΗ
    have hr := (theorem_183 Η (definition_53 Ξ₁)).2.2.mp hΗ
    rw [theorem_177] at hr
    simpa only [ReflectedDedekindFirstClass, unnumbered_definition_p105_l018_o01,
      theorem_177, Classical.not_not] using h.2 (definition_53 Η) hr
  · intro Η hΗ
    have hr := (theorem_183 Η (definition_53 Ξ₁)).1.mp hΗ
    rw [theorem_177] at hr
    simpa only [ReflectedDedekindFirstClass, unnumbered_definition_p105_l018_o01,
      theorem_177] using h.1 (definition_53 Η) hr
abbrev ReflectionTransfersDedekindBoundary := unnumbered_supporting_result_p105_l055_o01

end Landau.FoundationsOfAnalysis.ChapterIV.Section5
