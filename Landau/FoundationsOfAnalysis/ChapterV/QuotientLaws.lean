import Landau.FoundationsOfAnalysis.ChapterV.SubtractionLaws

/-!
# Complex quotient identities

Source: SRC-000372, Chapter V §5, printed pp. 102–105 (PDF 116–119).
Every quotient carries the source's nonzero-denominator condition. Product and
nested-quotient denominators are justified by proved nonvanishing lemmas.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

local infixl:65 " +𝚌 " => definition_60
local infixl:65 " -𝚌 " => definition_61
local infixl:70 " *𝚌 " => definition_63
local notation "quot" => definition_64

theorem complex_product_ne_zero {x y : ComplexNumber}
    (hx : x ≠ definition_58) (hy : y ≠ definition_58) : x *𝚌 y ≠ definition_58 := by
  intro h
  exact ((theorem_221 x y).mp h).elim hx hy

theorem complex_quotient_ne_zero (x y : ComplexNumber)
    (hx : x ≠ definition_58) (hy : y ≠ definition_58) : quot x y hy ≠ definition_58 := by
  intro h
  have hs := (complex_division_spec x y hy).1
  rw [h, complex_mul_zero] at hs
  exact hx hs.symm

theorem complex_mul_left_comm (x y z : ComplexNumber) : x *𝚌 (y *𝚌 z) = y *𝚌 (x *𝚌 z) := by
  rw [← theorem_226, theorem_220 x y, theorem_226]

theorem theorem_240 (x y : ComplexNumber) (hy : y ≠ definition_58) : quot x y hy *𝚌 y = x := by
  rw [theorem_220]
  exact (complex_division_spec x y hy).1
abbrev ComplexDivideThenMultiplyCancels := theorem_240

theorem theorem_241 (x y : ComplexNumber) (hy : y ≠ definition_58) : quot (x *𝚌 y) y hy = x :=
  ((complex_division_spec (x *𝚌 y) y hy).2 x (theorem_220 y x)).symm
abbrev ComplexMultiplyThenDivideCancels := theorem_241

theorem theorem_242 (x y : ComplexNumber) (hx : x ≠ definition_58) (hy : y ≠ definition_58) :
    quot x (quot x y hy) (complex_quotient_ne_zero x y hx hy) = y :=
  ((complex_division_spec x _ _).2 y (theorem_240 x y hy)).symm
abbrev ComplexDividingByQuotientRecoversDivisor := theorem_242

theorem theorem_243 (x y z : ComplexNumber) (hy : y ≠ definition_58) (hz : z ≠ definition_58) :
    quot (quot x y hy) z hz = quot x (y *𝚌 z) (complex_product_ne_zero hy hz) := by
  apply (complex_division_spec x _ _).2
  rw [theorem_226, (complex_division_spec _ z hz).1, (complex_division_spec x y hy).1]
abbrev ComplexSuccessiveDivisionsCombine := theorem_243

theorem theorem_244 (x y z : ComplexNumber) (hz : z ≠ definition_58) :
    quot (x *𝚌 y) z hz = x *𝚌 quot y z hz := by
  apply Eq.symm
  apply (complex_division_spec _ z hz).2
  rw [complex_mul_left_comm, (complex_division_spec y z hz).1]
abbrev ComplexProductDividedByThirdReassociates := theorem_244

theorem theorem_245 (x y z : ComplexNumber) (hy : y ≠ definition_58) (hz : z ≠ definition_58) :
    quot x y hy *𝚌 z = quot x (quot y z hz) (complex_quotient_ne_zero y z hy hz) := by
  apply (complex_division_spec x _ _).2
  rw [complex_mul_left_comm, theorem_240, theorem_240]
abbrev ComplexMultiplyingQuotientReassociates := theorem_245

theorem complex_product_mul_quotient (x y z : ComplexNumber) (hy : y ≠ definition_58) :
    (y *𝚌 z) *𝚌 quot x y hy = x *𝚌 z := by
  rw [theorem_220 (y *𝚌 z), ← theorem_226, theorem_240]

theorem theorem_246 (x y z : ComplexNumber) (hy : y ≠ definition_58) (hz : z ≠ definition_58) :
    quot (x *𝚌 z) (y *𝚌 z) (complex_product_ne_zero hy hz) = quot x y hy := by
  exact ((complex_division_spec _ _ _).2 _ (complex_product_mul_quotient x y z hy)).symm
abbrev ComplexQuotientCancelsCommonFactor := theorem_246

theorem theorem_247 (x y z u : ComplexNumber) (hy : y ≠ definition_58) (hu : u ≠ definition_58) :
    quot x y hy *𝚌 quot z u hu = quot (x *𝚌 z) (y *𝚌 u) (complex_product_ne_zero hy hu) := by
  apply (complex_division_spec _ _ _).2
  calc
    (y *𝚌 u) *𝚌 (quot x y hy *𝚌 quot z u hu) =
        (y *𝚌 quot x y hy) *𝚌 (u *𝚌 quot z u hu) := by
      simp only [theorem_226, complex_mul_left_comm]
    _ = x *𝚌 z := by rw [(complex_division_spec x y hy).1, (complex_division_spec z u hu).1]
abbrev ComplexProductOfQuotients := theorem_247

theorem theorem_248 (x y z u : ComplexNumber)
    (hy : y ≠ definition_58) (hz : z ≠ definition_58) (hu : u ≠ definition_58) :
    quot (quot x y hy) (quot z u hu) (complex_quotient_ne_zero z u hz hu) =
      quot (x *𝚌 u) (y *𝚌 z) (complex_product_ne_zero hy hz) := by
  apply Eq.symm
  apply (complex_division_spec _ _ _).2
  rw [theorem_247]
  simpa only [theorem_226, theorem_220, complex_mul_left_comm] using
    theorem_246 x y (u *𝚌 z) hy (complex_product_ne_zero hu hz)
abbrev ComplexQuotientOfQuotients := theorem_248

theorem theorem_249 (x : ComplexNumber) (hx : x ≠ definition_58) : quot definition_58 x hx = definition_58 :=
  ((complex_division_spec _ _ _).2 _ (complex_mul_zero x)).symm
abbrev ComplexZeroDividedByNonzeroIsZero := theorem_249

theorem theorem_250 (x : ComplexNumber) (hx : x ≠ definition_58) : quot x x hx = definition_59 :=
  ((complex_division_spec _ _ _).2 _ (theorem_222 x)).symm
abbrev ComplexSelfQuotientIsOne := theorem_250

theorem theorem_251 (x y : ComplexNumber) (hy : y ≠ definition_58) :
    quot x y hy = definition_59 ↔ x = y := by
  constructor
  · intro h
    have hs := (complex_division_spec x y hy).1
    rw [h, theorem_222] at hs
    exact hs.symm
  · rintro rfl
    exact theorem_250 _ hy
abbrev ComplexQuotientIsOneExactlyWhenEqual := theorem_251

theorem theorem_252 (x y z u : ComplexNumber) (hy : y ≠ definition_58) (hu : u ≠ definition_58) :
    quot x y hy = quot z u hu ↔ x *𝚌 u = y *𝚌 z := by
  have hleft := complex_product_mul_quotient x y u hy
  have hright : (y *𝚌 u) *𝚌 quot z u hu = y *𝚌 z := by
    rw [theorem_226, (complex_division_spec z u hu).1]
  constructor
  · intro h
    rw [← hleft, h, hright]
  · intro h
    apply complex_mul_left_cancel (y *𝚌 u) (complex_product_ne_zero hy hu)
    rw [hleft, hright, h]
abbrev ComplexEqualQuotientsHaveEqualCrossProducts := theorem_252

theorem theorem_253 (x y z : ComplexNumber) (hy : y ≠ definition_58) :
    quot x y hy +𝚌 quot z y hy = quot (x +𝚌 z) y hy := by
  apply (complex_division_spec _ _ _).2
  rw [theorem_227, (complex_division_spec x y hy).1, (complex_division_spec z y hy).1]
abbrev ComplexSumOfQuotientsWithCommonDenominator := theorem_253

theorem theorem_254 (x y z u : ComplexNumber) (hy : y ≠ definition_58) (hu : u ≠ definition_58) :
    quot x y hy +𝚌 quot z u hu =
      quot (x *𝚌 u +𝚌 y *𝚌 z) (y *𝚌 u) (complex_product_ne_zero hy hu) := by
  apply (complex_division_spec _ _ _).2
  rw [theorem_227, complex_product_mul_quotient x y u hy, theorem_226,
    (complex_division_spec z u hu).1]
abbrev ComplexSumOfQuotients := theorem_254

theorem theorem_255 (x y z : ComplexNumber) (hy : y ≠ definition_58) :
    quot x y hy -𝚌 quot z y hy = quot (x -𝚌 z) y hy := by
  apply (complex_division_spec _ _ _).2
  rw [theorem_228, (complex_division_spec x y hy).1, (complex_division_spec z y hy).1]
abbrev ComplexDifferenceOfQuotientsWithCommonDenominator := theorem_255

theorem theorem_256 (x y z u : ComplexNumber) (hy : y ≠ definition_58) (hu : u ≠ definition_58) :
    quot x y hy -𝚌 quot z u hu =
      quot (x *𝚌 u -𝚌 y *𝚌 z) (y *𝚌 u) (complex_product_ne_zero hy hu) := by
  apply (complex_division_spec _ _ _).2
  rw [theorem_228, complex_product_mul_quotient x y u hy, theorem_226,
    (complex_division_spec z u hu).1]
abbrev ComplexDifferenceOfQuotients := theorem_256

end Landau.FoundationsOfAnalysis.ChapterV
