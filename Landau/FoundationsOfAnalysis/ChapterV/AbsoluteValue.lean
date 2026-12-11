import Landau.FoundationsOfAnalysis.ChapterV.Conjugation

/-!
# Complex absolute value

Source: SRC-000372, Chapter V §7, printed pp. 108–111 (PDF 122–125).
The square root is defined only for nonnegative reals. Its positive branch uses
the actual cut constructed in Theorem 161, and its zero branch is Definition 67.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

open ChapterIV (RealNumber)
local infixl:65 " +ᵣ " => ChapterIV.definition_52
local infixl:65 " -ᵣ " => ChapterIV.definition_54
local infixl:70 " *ᵣ " => ChapterIV.definition_55
local infix:50 " <ᵣ " => ChapterIV.definition_46
local infix:50 " >ᵣ " => ChapterIV.definition_45
local infix:50 " ≤ᵣ " => ChapterIV.definition_48
local infix:50 " ≥ᵣ " => ChapterIV.definition_47

def definition_66 (ζ : ChapterIII.Cut) : ChapterIII.Cut := ChapterIII.squareRootCut ζ
abbrev PositiveSquareRoot := definition_66

def definition_67 : RealNumber := .zero
abbrev ZeroSquareRoot := definition_67

def nonnegativeSquareRoot (Ξ : RealNumber) (hΞ : Ξ ≥ᵣ .zero) : RealNumber := by
  cases Ξ with
  | positive ξ => exact .positive (definition_66 ξ)
  | zero => exact definition_67
  | negative ξ =>
    have hf : False := by
      rcases hΞ with h | h
      · exact h
      · cases h
    exact False.elim hf

theorem nonnegativeSquareRoot_square (Ξ : RealNumber) (hΞ : Ξ ≥ᵣ .zero) :
    nonnegativeSquareRoot Ξ hΞ *ᵣ nonnegativeSquareRoot Ξ hΞ = Ξ := by
  cases Ξ with
  | positive ξ => exact congrArg ChapterIV.definition_43.positive (ChapterIII.squareRootCut_square ξ)
  | zero => rfl
  | negative ξ => rcases hΞ with h | h; exact False.elim h; cases h

theorem nonnegativeSquareRoot_nonnegative (Ξ : RealNumber) (hΞ : Ξ ≥ᵣ .zero) :
    nonnegativeSquareRoot Ξ hΞ ≥ᵣ .zero := by
  cases Ξ with
  | positive ξ => exact Or.inl trivial
  | zero => exact Or.inr rfl
  | negative ξ => rcases hΞ with h | h; exact False.elim h; cases h

theorem real_square_nonnegative (Ξ : RealNumber) : Ξ *ᵣ Ξ ≥ᵣ .zero := by
  cases Ξ <;> simp [ChapterIV.definition_55, ChapterIV.definition_47, ChapterIV.definition_45]

theorem real_sum_squares_nonnegative (Ξ Η : RealNumber) : Ξ *ᵣ Ξ +ᵣ Η *ᵣ Η ≥ᵣ .zero :=
  ChapterIV.theorem_191 (real_square_nonnegative Ξ) (real_square_nonnegative Η)

noncomputable def definition_68 (x : ComplexNumber) : RealNumber :=
  nonnegativeSquareRoot (x.1 *ᵣ x.1 +ᵣ x.2 *ᵣ x.2) (real_sum_squares_nonnegative x.1 x.2)
noncomputable abbrev ComplexAbsoluteValue := definition_68

theorem complex_absolute_square (x : ComplexNumber) :
    definition_68 x *ᵣ definition_68 x = x.1 *ᵣ x.1 +ᵣ x.2 *ᵣ x.2 :=
  nonnegativeSquareRoot_square _ _

theorem complex_absolute_nonnegative (x : ComplexNumber) : definition_68 x ≥ᵣ .zero :=
  nonnegativeSquareRoot_nonnegative _ _

theorem complex_absolute_eq_zero_iff (x : ComplexNumber) : definition_68 x = .zero ↔ x = definition_58 := by
  constructor
  · intro h
    have hs := complex_absolute_square x
    rw [h, real_mul_zero] at hs
    rcases (real_sum_squares_eq_zero _ _).mp hs.symm with ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂
  · rintro rfl
    rfl

theorem theorem_264 (x : ComplexNumber) :
    (x ≠ definition_58 → definition_68 x >ᵣ .zero) ∧
    (x = definition_58 → definition_68 x = .zero) := by
  refine ⟨?_, (complex_absolute_eq_zero_iff x).mpr⟩
  intro hx
  rcases complex_absolute_nonnegative x with hg | he
  · exact hg
  · exact False.elim (hx ((complex_absolute_eq_zero_iff x).mp he))
abbrev ComplexAbsoluteValueIsPositiveExactlyOffZero := theorem_264

theorem real_nonnegative_square_lt {Ξ Η : RealNumber} (hΞ : Ξ ≥ᵣ .zero) (h : Ξ <ᵣ Η) :
    Ξ *ᵣ Ξ <ᵣ Η *ᵣ Η := by
  cases Ξ <;> cases Η <;>
    simp_all [ChapterIV.definition_47, ChapterIV.definition_45, ChapterIV.definition_46, ChapterIV.definition_55]
  exact ChapterIII.theorem_147 h h

theorem real_nonnegative_square_le_reflect {Ξ Η : RealNumber}
    (_hΞ : Ξ ≥ᵣ .zero) (hΗ : Η ≥ᵣ .zero) (hs : Ξ *ᵣ Ξ ≤ᵣ Η *ᵣ Η) : Ξ ≤ᵣ Η := by
  rcases (ChapterIV.theorem_167 Ξ Η).1 with he | hg | hl
  · exact Or.inr he
  · exact False.elim (ChapterIV.real_le_not_reverse_lt hs (real_nonnegative_square_lt hΗ hg))
  · exact Or.inl hl

theorem real_nonnegative_square_injective {Ξ Η : RealNumber}
    (hΞ : Ξ ≥ᵣ .zero) (hΗ : Η ≥ᵣ .zero) (he : Ξ *ᵣ Ξ = Η *ᵣ Η) : Ξ = Η := by
  have h₁ := real_nonnegative_square_le_reflect hΞ hΗ (Or.inr he)
  have h₂ := real_nonnegative_square_le_reflect hΗ hΞ (Or.inr he.symm)
  rcases h₁ with hl | he
  · exact False.elim (ChapterIV.real_le_not_reverse_lt h₂ hl)
  · exact he

theorem real_absolute_square (Ξ : RealNumber) :
    ChapterIV.definition_44 Ξ *ᵣ ChapterIV.definition_44 Ξ = Ξ *ᵣ Ξ := by
  cases Ξ <;> rfl

theorem real_square_le_sum_squares (Ξ Η : RealNumber) : Ξ *ᵣ Ξ ≤ᵣ Ξ *ᵣ Ξ +ᵣ Η *ᵣ Η := by
  have h := ChapterIV.theorem_191 (Or.inr rfl : Ξ *ᵣ Ξ ≥ᵣ Ξ *ᵣ Ξ) (real_square_nonnegative Η)
  rw [ChapterIV.real_add_zero] at h
  exact (ChapterIV.theorem_168 _ _).mp h

theorem theorem_265 (Ξ Η : RealNumber) :
    definition_68 (Ξ, Η) ≥ᵣ ChapterIV.definition_44 Ξ ∧
    definition_68 (Ξ, Η) ≥ᵣ ChapterIV.definition_44 Η := by
  constructor
  · apply (ChapterIV.theorem_168 _ _).mpr
    apply real_nonnegative_square_le_reflect (ChapterIV.theorem_170 Ξ) (complex_absolute_nonnegative _)
    rw [real_absolute_square, complex_absolute_square]
    exact real_square_le_sum_squares Ξ Η
  · apply (ChapterIV.theorem_168 _ _).mpr
    apply real_nonnegative_square_le_reflect (ChapterIV.theorem_170 Η) (complex_absolute_nonnegative _)
    rw [real_absolute_square, complex_absolute_square, ChapterIV.theorem_175]
    exact real_square_le_sum_squares Η Ξ
abbrev ComplexAbsoluteValueBoundsBothCoordinates := theorem_265

theorem real_pair_mul (Ξ Η : RealNumber) :
    definition_63 (Ξ, .zero) (Η, .zero) = (Ξ *ᵣ Η, .zero) := by
  apply Prod.ext
  · change (Ξ *ᵣ Η) -ᵣ ChapterIV.definition_43.zero = Ξ *ᵣ Η
    exact ChapterIV.real_add_zero _
  · change Ξ *ᵣ ChapterIV.definition_43.zero +ᵣ ChapterIV.definition_43.zero = ChapterIV.definition_43.zero
    rw [real_mul_zero]
    rfl

theorem theorem_266 (Ξ Η : RealNumber)
    (he : definition_63 (Ξ, .zero) (Ξ, .zero) = definition_63 (Η, .zero) (Η, .zero))
    (hΞ : Ξ ≥ᵣ .zero) (hΗ : Η ≥ᵣ .zero) : Ξ = Η := by
  rw [real_pair_mul, real_pair_mul] at he
  exact real_nonnegative_square_injective hΞ hΗ (congrArg Prod.fst he)
abbrev NonnegativeRealPairsWithEqualSquaresAreEqual := theorem_266

theorem complex_mul_conjugate (x : ComplexNumber) :
    definition_63 x (definition_65 x) = (x.1 *ᵣ x.1 +ᵣ x.2 *ᵣ x.2, .zero) := by
  apply Prod.ext
  · simp only [definition_63, definition_65, (ChapterIV.theorem_197 _ _).2,
      ChapterIV.definition_54, ChapterIV.theorem_177]
  · change x.1 *ᵣ ChapterIV.definition_53 x.2 +ᵣ x.2 *ᵣ x.1 = ChapterIV.definition_43.zero
    rw [(ChapterIV.theorem_197 _ _).2, ChapterIV.theorem_194 x.2 x.1,
      ChapterIV.theorem_175, ChapterIV.theorem_179]

theorem theorem_267 (x : ComplexNumber) :
    definition_63 (definition_68 x, .zero) (definition_68 x, .zero) = definition_63 x (definition_65 x) := by
  rw [real_pair_mul, complex_absolute_square, complex_mul_conjugate]
abbrev ComplexAbsoluteSquareEqualsProductWithConjugate := theorem_267

theorem real_nonnegative_mul {Ξ Η : RealNumber} (hΞ : Ξ ≥ᵣ .zero) (hΗ : Η ≥ᵣ .zero) :
    Ξ *ᵣ Η ≥ᵣ .zero := by
  cases Ξ <;> cases Η <;>
    simp_all [ChapterIV.definition_47, ChapterIV.definition_45, ChapterIV.definition_55]

theorem theorem_268 (x y : ComplexNumber) : definition_68 (definition_63 x y) = definition_68 x *ᵣ definition_68 y := by
  apply theorem_266
  · rw [theorem_267, theorem_261]
    calc
      definition_63 (definition_63 x y) (definition_63 (definition_65 x) (definition_65 y)) =
          definition_63 (definition_63 x (definition_65 x)) (definition_63 y (definition_65 y)) := by
        simp only [theorem_226, complex_mul_left_comm]
      _ = definition_63
          (definition_63 (definition_68 x, .zero) (definition_68 y, .zero))
          (definition_63 (definition_68 x, .zero) (definition_68 y, .zero)) := by
        rw [← theorem_267, ← theorem_267]
        simp only [theorem_226, complex_mul_left_comm]
      _ = _ := by rw [real_pair_mul]
  · exact complex_absolute_nonnegative _
  · exact real_nonnegative_mul (complex_absolute_nonnegative _) (complex_absolute_nonnegative _)
abbrev ComplexAbsoluteValuePreservesMultiplication := theorem_268

theorem theorem_269 (x y : ComplexNumber) (hy : y ≠ definition_58) :
    definition_68 (definition_64 x y hy) = ChapterIV.definition_56 (definition_68 x) (definition_68 y)
      (fun h => hy ((complex_absolute_eq_zero_iff y).mp h)) := by
  apply (ChapterIV.real_division_spec _ _ _).2
  rw [← theorem_268, (complex_division_spec x y hy).1]
abbrev ComplexAbsoluteValuePreservesDivision := theorem_269

theorem real_absolute_ge_self (Ξ : RealNumber) : ChapterIV.definition_44 Ξ ≥ᵣ Ξ := by
  cases Ξ with
  | positive ξ => exact Or.inr rfl
  | zero => exact Or.inr rfl
  | negative ξ => exact Or.inl trivial

theorem real_ge_trans {Ξ Η Ζ : RealNumber} (h₁ : Ξ ≥ᵣ Η) (h₂ : Η ≥ᵣ Ζ) : Ξ ≥ᵣ Ζ :=
  (ChapterIV.theorem_168 _ _).mpr (ChapterIV.theorem_173
    ((ChapterIV.theorem_168 _ _).mp h₂) ((ChapterIV.theorem_168 _ _).mp h₁))

theorem theorem_270 (x y : ComplexNumber) (h : definition_60 x y = definition_59) :
    definition_68 x +ᵣ definition_68 y ≥ᵣ ChapterIV.realOne := by
  have hx := real_ge_trans (theorem_265 x.1 x.2).1 (real_absolute_ge_self x.1)
  have hy := real_ge_trans (theorem_265 y.1 y.2).1 (real_absolute_ge_self y.1)
  have hs := ChapterIV.theorem_191 hx hy
  have he : x.1 +ᵣ y.1 = ChapterIV.realOne := congrArg Prod.fst h
  rw [he] at hs
  exact hs
abbrev ComplexSumOneHasAbsoluteSumAtLeastOne := theorem_270

theorem real_mul_ge_of_positive {Ξ Η Ζ : RealNumber} (h : Ξ ≥ᵣ Η) (hΖ : Ζ >ᵣ .zero) :
    Ξ *ᵣ Ζ ≥ᵣ Η *ᵣ Ζ := by
  rcases h with hg | he
  · exact Or.inl ((ChapterIV.theorem_203 hg Ζ).1 hΖ)
  · exact Or.inr (congrArg (fun X => X *ᵣ Ζ) he)

theorem theorem_271 (x y : ComplexNumber) :
    definition_68 (definition_60 x y) ≤ᵣ definition_68 x +ᵣ definition_68 y := by
  classical
  by_cases hs : definition_60 x y = definition_58
  · rw [(complex_absolute_eq_zero_iff _).mpr hs]
    exact (ChapterIV.theorem_168 _ _).mp
      (ChapterIV.theorem_191 (complex_absolute_nonnegative x) (complex_absolute_nonnegative y))
  · have hsum : definition_60 (definition_64 x (definition_60 x y) hs)
        (definition_64 y (definition_60 x y) hs) = definition_59 := by
      rw [theorem_253, theorem_250]
    have hb := theorem_270 _ _ hsum
    rw [theorem_269, theorem_269] at hb
    have hm := real_mul_ge_of_positive hb ((theorem_264 _).1 hs)
    rw [real_mul_add_right, ChapterIV.theorem_194 (ChapterIV.definition_56 _ _ _),
      (ChapterIV.real_division_spec _ _ _).1,
      ChapterIV.theorem_194 (ChapterIV.definition_56 _ _ _),
      (ChapterIV.real_division_spec _ _ _).1,
      ChapterIV.theorem_194 ChapterIV.realOne, ChapterIV.theorem_195] at hm
    exact (ChapterIV.theorem_168 _ _).mp hm
abbrev ComplexTriangleInequality := theorem_271

theorem theorem_272 (x : ComplexNumber) : definition_68 (definition_62 x) = definition_68 x := by
  apply real_nonnegative_square_injective (complex_absolute_nonnegative _) (complex_absolute_nonnegative _)
  rw [complex_absolute_square, complex_absolute_square]
  change ChapterIV.definition_53 x.1 *ᵣ ChapterIV.definition_53 x.1 +ᵣ
      ChapterIV.definition_53 x.2 *ᵣ ChapterIV.definition_53 x.2 = x.1 *ᵣ x.1 +ᵣ x.2 *ᵣ x.2
  rw [ChapterIV.theorem_198, ChapterIV.theorem_198]
abbrev ComplexNegationPreservesAbsoluteValue := theorem_272

theorem real_add_le_right {Ξ Η : RealNumber} (h : Ξ ≤ᵣ Η) (Ζ : RealNumber) :
    Ξ +ᵣ Ζ ≤ᵣ Η +ᵣ Ζ := by
  rcases h with hl | he
  · exact Or.inl ((ChapterIV.theorem_188 Ξ Η Ζ).2.2 hl)
  · exact Or.inr (congrArg (fun X => X +ᵣ Ζ) he)

theorem real_add_sub_cancel (Ξ Η : RealNumber) : (Ξ +ᵣ Η) -ᵣ Η = Ξ :=
  ((ChapterIV.theorem_187 _ _).2 Ξ (ChapterIV.theorem_175 Η Ξ)).symm

theorem real_sub_le_of_le_add {Ξ Η Ζ : RealNumber} (h : Ξ ≤ᵣ Η +ᵣ Ζ) : Ξ -ᵣ Η ≤ᵣ Ζ := by
  have hh := real_add_le_right h (ChapterIV.definition_53 Η)
  change Ξ -ᵣ Η ≤ᵣ (Η +ᵣ Ζ) -ᵣ Η at hh
  rw [ChapterIV.theorem_175 Η Ζ, real_add_sub_cancel] at hh
  exact hh

theorem real_absolute_le_of_both_bounds {Ξ Η : RealNumber}
    (h₁ : Ξ ≤ᵣ Η) (h₂ : ChapterIV.definition_53 Ξ ≤ᵣ Η) : ChapterIV.definition_44 Ξ ≤ᵣ Η := by
  cases Ξ with
  | positive ξ => exact h₁
  | zero => exact h₁
  | negative ξ => exact h₂

theorem theorem_273 (x y : ComplexNumber) :
    definition_68 (definition_61 x y) ≥ᵣ ChapterIV.definition_44 (definition_68 x -ᵣ definition_68 y) := by
  have h₁ := theorem_271 y (definition_61 x y)
  rw [theorem_209, theorem_230] at h₁
  have h₂ := theorem_271 x (definition_61 y x)
  rw [theorem_209, theorem_230, ← theorem_219 x y, theorem_272] at h₂
  apply (ChapterIV.theorem_168 _ _).mpr
  apply real_absolute_le_of_both_bounds (real_sub_le_of_le_add h₁)
  rw [ChapterIV.theorem_181]
  exact real_sub_le_of_le_add h₂
abbrev ComplexReverseTriangleInequality := theorem_273

namespace Section7

/-- Supporting assertion in the proof of Theorem 265, printed p. 108 (PDF 122). -/
theorem unnumbered_supporting_result_p122_l029_o01 (Ξ Η : RealNumber)
    (hs : Ξ *ᵣ Ξ ≥ᵣ Η *ᵣ Η) (hΞ : Ξ ≥ᵣ .zero) (hΗ : Η ≥ᵣ .zero) : Ξ ≥ᵣ Η :=
  (ChapterIV.theorem_168 _ _).mpr
    (real_nonnegative_square_le_reflect hΗ hΞ ((ChapterIV.theorem_168 _ _).mp hs))
abbrev NonnegativeSquareComparisonReflectsOrder := unnumbered_supporting_result_p122_l029_o01

/-- Supporting assertion in the proof of Theorem 273, printed p. 111 (PDF 125). -/
theorem unnumbered_supporting_result_p125_l012_o01 (Ξ Η : RealNumber)
    (h₁ : Ξ ≥ᵣ Η) (h₂ : Ξ ≥ᵣ ChapterIV.definition_53 Η) : Ξ ≥ᵣ ChapterIV.definition_44 Η :=
  (ChapterIV.theorem_168 _ _).mpr
    (real_absolute_le_of_both_bounds ((ChapterIV.theorem_168 _ _).mp h₁)
      ((ChapterIV.theorem_168 _ _).mp h₂))
abbrev UpperBoundsForBothSignsBoundAbsoluteValue := unnumbered_supporting_result_p125_l012_o01

/-- The absolute value is one of the two signed alternatives (PDF 125, line 13). -/
theorem unnumbered_supporting_result_p125_l013_o01 (Η : RealNumber) :
    ChapterIV.definition_44 Η = Η ∨
      ChapterIV.definition_44 Η = ChapterIV.definition_53 Η := by
  cases Η with
  | positive _ => exact Or.inl rfl
  | zero => exact Or.inl rfl
  | negative _ => exact Or.inr rfl
abbrev RealAbsoluteValueEqualsSelfOrNegative := unnumbered_supporting_result_p125_l013_o01

end Section7

end Landau.FoundationsOfAnalysis.ChapterV
