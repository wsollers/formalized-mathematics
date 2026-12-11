import Landau.FoundationsOfAnalysis.ChapterV.PowerLaws

/-!
# Incorporation of the real numbers

Source: SRC-000372, Chapter V §10, printed pp. 131–133 (PDF 145–147).
The real embedding and the transferred classifications remain explicit. No
ordering is imposed on arbitrary complex numbers. The positive integral
complex numbers form an actual subtype for the five Peano properties.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

open ChapterIV (RealNumber)

theorem real_pair_ne_zero (Ξ : RealNumber) (h : Ξ ≠ .zero) :
    (Ξ, ChapterIV.definition_43.zero) ≠ definition_58 :=
  fun he => h (congrArg Prod.fst he)

theorem real_pair_absolute (Ξ : RealNumber) :
    definition_68 (Ξ, ChapterIV.definition_43.zero) = ChapterIV.definition_44 Ξ := by
  apply real_nonnegative_square_injective (complex_absolute_nonnegative _) (ChapterIV.theorem_170 Ξ)
  rw [complex_absolute_square, real_absolute_square]
  change ChapterIV.definition_52 (ChapterIV.definition_55 Ξ Ξ)
    (ChapterIV.definition_55 .zero .zero) = ChapterIV.definition_55 Ξ Ξ
  rw [real_mul_zero, ChapterIV.real_add_zero]

theorem theorem_298 (Ξ Η : RealNumber) :
    (ChapterIV.definition_52 Ξ Η, ChapterIV.definition_43.zero) = definition_60 (Ξ, .zero) (Η, .zero) ∧
    (ChapterIV.definition_54 Ξ Η, ChapterIV.definition_43.zero) = definition_61 (Ξ, .zero) (Η, .zero) ∧
    (ChapterIV.definition_55 Ξ Η, ChapterIV.definition_43.zero) = definition_63 (Ξ, .zero) (Η, .zero) ∧
    (∀ h : Η ≠ .zero, (ChapterIV.definition_56 Ξ Η h, ChapterIV.definition_43.zero) =
      definition_64 (Ξ, .zero) (Η, .zero) (real_pair_ne_zero Η h)) ∧
    (ChapterIV.definition_53 Ξ, ChapterIV.definition_43.zero) = definition_62 (Ξ, .zero) ∧
    definition_68 (Ξ, ChapterIV.definition_43.zero) = ChapterIV.definition_44 Ξ := by
  refine ⟨rfl, rfl, (real_pair_mul Ξ Η).symm, ?_, rfl, real_pair_absolute Ξ⟩
  intro h
  apply (complex_division_spec _ _ _).2
  rw [real_pair_mul, (ChapterIV.real_division_spec Ξ Η h).1]
abbrev RealEmbeddingPreservesArithmeticAndAbsoluteValue := theorem_298

def ComplexNatural := {z : ComplexNumber // ∃ x : ChapterI.Natural, z = complexOfNatural x}

def complexNaturalOfNatural (x : ChapterI.Natural) : ComplexNatural := ⟨complexOfNatural x, x, rfl⟩

theorem complexNatural_cases (z : ComplexNatural) : ∃ x, z = complexNaturalOfNatural x := by
  rcases z.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

theorem complexNaturalOfNatural_injective {x y : ChapterI.Natural}
    (h : complexNaturalOfNatural x = complexNaturalOfNatural y) : x = y := by
  have he := congrArg (fun z : ComplexNatural => z.val.1) h
  exact naturalCut_injective (ChapterIV.definition_43.positive.inj he)

noncomputable def complexNaturalToNatural (z : ComplexNatural) : ChapterI.Natural :=
  Classical.choose (complexNatural_cases z)

theorem complexNaturalToNatural_spec (z : ComplexNatural) :
    complexNaturalOfNatural (complexNaturalToNatural z) = z :=
  (Classical.choose_spec (complexNatural_cases z)).symm

theorem complexNaturalToNatural_ofNatural (x : ChapterI.Natural) :
    complexNaturalToNatural (complexNaturalOfNatural x) = x :=
  complexNaturalOfNatural_injective (complexNaturalToNatural_spec _)

noncomputable def complexNaturalSuccessor (z : ComplexNatural) : ComplexNatural :=
  complexNaturalOfNatural (ChapterI.successor (complexNaturalToNatural z))

theorem complexNaturalSuccessor_ofNatural (x : ChapterI.Natural) :
    complexNaturalSuccessor (complexNaturalOfNatural x) = complexNaturalOfNatural (ChapterI.successor x) := by
  rw [complexNaturalSuccessor, complexNaturalToNatural_ofNatural]

theorem theorem_299 :
    (∃ z : ComplexNatural, z = complexNaturalOfNatural 1) ∧
    (∀ z : ComplexNatural, UniqueExists (fun w => w = complexNaturalSuccessor z)) ∧
    (∀ z, complexNaturalSuccessor z ≠ complexNaturalOfNatural 1) ∧
    (∀ z w, complexNaturalSuccessor z = complexNaturalSuccessor w → z = w) ∧
    (∀ P : ComplexNatural → Prop, P (complexNaturalOfNatural 1) →
      (∀ z, P z → P (complexNaturalSuccessor z)) → ∀ z, P z) := by
  refine ⟨⟨complexNaturalOfNatural 1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨complexNaturalSuccessor z, rfl, fun _ h => h⟩
  · intro z h
    exact ChapterI.axiom_3 _ (complexNaturalOfNatural_injective h)
  · intro z w h
    have he := ChapterI.axiom_4 (complexNaturalOfNatural_injective h)
    rw [← complexNaturalToNatural_spec z, ← complexNaturalToNatural_spec w, he]
  · intro P base step z
    have hi := ChapterI.axiom_5 (fun x => P (complexNaturalOfNatural x)) base
      (fun x hx => by simpa only [complexNaturalSuccessor_ofNatural] using step _ hx)
    rw [← complexNaturalToNatural_spec z]
    exact hi _
abbrev PositiveIntegralComplexNumbersSatisfyThePeanoAxioms := theorem_299

def definition_72 (Ξ : RealNumber) : ComplexNumber := (Ξ, .zero)
abbrev RealNumberAsComplex := definition_72

/-- Classification clauses of Definition 72. -/
def IsRealComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ

def IsIntegralComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ ∧ ChapterIV.definition_51 Ξ

def IsRationalComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ ∧ ChapterIV.definition_49 Ξ

def IsIrrationalComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ ∧ ChapterIV.definition_50 Ξ

def IsPositiveComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ ∧ ChapterIV.IsPositive Ξ

def IsNegativeComplex (z : ComplexNumber) : Prop := ∃ Ξ, z = definition_72 Ξ ∧ ChapterIV.IsNegative Ξ

def definition_73 : ComplexNumber := (.zero, ChapterIV.realOne)
abbrev ImaginaryUnit := definition_73

theorem theorem_300 : definition_63 definition_73 definition_73 = definition_62 definition_59 := by
  apply Prod.ext
  · change ChapterIV.definition_54 (ChapterIV.definition_55 .zero .zero)
      (ChapterIV.definition_55 ChapterIV.realOne ChapterIV.realOne) = ChapterIV.definition_53 ChapterIV.realOne
    rw [real_mul_zero, ChapterIV.theorem_195]
    rfl
  · rfl
abbrev ImaginaryUnitSquaredIsNegativeOne := theorem_300

theorem complex_cartesian_form (Ξ Η : RealNumber) :
    definition_60 (definition_72 Ξ) (definition_63 (definition_72 Η) definition_73) = (Ξ, Η) := by
  apply Prod.ext
  · change ChapterIV.definition_52 Ξ (ChapterIV.definition_54 (ChapterIV.definition_55 Η .zero)
      (ChapterIV.definition_55 .zero ChapterIV.realOne)) = Ξ
    rw [real_mul_zero]
    exact ChapterIV.real_add_zero Ξ
  · change ChapterIV.definition_52 .zero (ChapterIV.definition_52
      (ChapterIV.definition_55 Η ChapterIV.realOne) (ChapterIV.definition_55 .zero .zero)) = Η
    rw [ChapterIV.theorem_195, real_mul_zero, ChapterIV.real_add_zero, ChapterIV.theorem_175,
      ChapterIV.real_add_zero]

theorem theorem_301 :
    (∀ Ξ Η : RealNumber, definition_60 (definition_72 Ξ)
      (definition_63 (definition_72 Η) definition_73) = (Ξ, Η)) ∧
    (∀ z : ComplexNumber, UniqueExists (fun p : RealNumber × RealNumber =>
      z = definition_60 (definition_72 p.1) (definition_63 (definition_72 p.2) definition_73))) := by
  refine ⟨complex_cartesian_form, ?_⟩
  intro z
  refine ⟨z, (complex_cartesian_form z.1 z.2).symm, ?_⟩
  intro p hp
  rw [complex_cartesian_form] at hp
  exact hp.symm
abbrev ComplexNumbersHaveUniqueCartesianRepresentations := theorem_301

end Landau.FoundationsOfAnalysis.ChapterV
