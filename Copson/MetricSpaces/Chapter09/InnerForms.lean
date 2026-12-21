import Copson.MetricSpaces.Chapter09.VectorSpaces
import Mathlib.LinearAlgebra.CrossProduct

noncomputable section
open scoped ComplexConjugate
namespace Copson.MetricSpaces.Chapter09

abbrev p144_l16 (x y : RealTriples) : Fin 3 → ℝ := crossProduct x y
abbrev TripleVectorProduct := p144_l16

theorem p144_l16_b (x y : RealTriples) :
    inner ℝ y x = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ, add_assoc]
abbrev TripleScalarProduct := p144_l16_b

theorem p144_l19 (x : RealTriples) : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
abbrev TripleSquareLength := p144_l19

-- Keep the codomain complex even when the scalars are real.
structure p144_l23 {K E : Type*} [RCLike K] [AddCommGroup E] [Module K E]
    (scalars : K →+* ℂ) (pairing : E → E → ℂ) : Prop where
  addFirst : ∀ x z y, pairing (x + z) y = pairing x y + pairing z y
  scaleFirst : ∀ (scalar : K) x y, pairing (scalar • x) y = scalars scalar * pairing x y
  swap : ∀ x y, conj (pairing x y) = pairing y x
  nonnegative : ∀ x, 0 ≤ (pairing x x).re
  definite : ∀ x, pairing x x = 0 ↔ x = 0
abbrev IsInnerForm {K E : Type*} [RCLike K] [AddCommGroup E] [Module K E]
    (scalars : K →+* ℂ) (pairing : E → E → ℂ) := p144_l23 scalars pairing

section Standard
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem p144_l26 (scalar : ℂ) (x z y : E) :
    inner ℂ y (x + z) = inner ℂ y x + inner ℂ y z ∧
    inner ℂ y (scalar • x) = scalar * inner ℂ y x :=
  ⟨inner_add_right _ _ _, inner_smul_right _ _ _⟩
abbrev FirstSlotLinear := @p144_l26

theorem p144_l27 (x y : E) : conj (inner ℂ y x) = inner ℂ x y := inner_conj_symm _ _
abbrev HermitianSwap := @p144_l27

theorem p144_l28 (x : E) : 0 ≤ (inner ℂ x x).re ∧ (inner ℂ x x).im = 0 :=
  ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) x⟩
abbrev RealNonnegativeDiagonal := @p144_l28

theorem p144_l29 (x : E) : inner ℂ x x = 0 ↔ x = 0 := inner_self_eq_zero
abbrev DefiniteInnerDiagonal := @p144_l29

lemma standardComplexForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsInnerForm (RingHom.id ℂ) (fun x y : E => inner ℂ y x) where
  addFirst x z y := (p144_l26 1 x z y).1
  scaleFirst scalar x y := (p144_l26 scalar x 0 y).2
  swap := p144_l27
  nonnegative x := (p144_l28 x).1
  definite := p144_l29
end Standard

section Forms
variable {K E : Type*} [RCLike K] [AddCommGroup E] [Module K E]
  {scalars : K →+* ℂ} {pairing : E → E → ℂ} (laws : IsInnerForm scalars pairing)
include laws

theorem p144_l30 (a b : K) (x z y : E) :
    pairing (a • x + b • z) y = scalars a * pairing x y + scalars b * pairing z y := by
  rw [laws.addFirst, laws.scaleFirst, laws.scaleFirst]
abbrev InnerLinearCombination := @p144_l30

theorem p145_l02 (a b : K) (x y z : E) :
    pairing x (a • y + b • z) =
      conj (scalars a) * pairing x y + conj (scalars b) * pairing x z := by
  rw [← laws.swap (a • y + b • z) x, p144_l30 laws, map_add, map_mul, map_mul,
    laws.swap, laws.swap]
abbrev InnerConjugateCombination := @p145_l02

theorem p145_l08 (scalar : K) (x y : E) :
    pairing (scalar • x) y = scalars scalar * pairing x y ∧
    pairing x (scalar • y) = conj (scalars scalar) * pairing x y := by
  refine ⟨laws.scaleFirst scalar x y, ?_⟩
  rw [← laws.swap (scalar • y) x, laws.scaleFirst, map_mul, laws.swap]
abbrev ScalingEitherSlot := @p145_l08

theorem p145_l09 (x y : E) : pairing 0 y = 0 ∧ pairing x 0 = 0 := by
  simpa using p145_l08 laws (0 : K) x y
abbrev InnerZeroSlots := @p145_l09

lemma secondSlotAdd (x y z : E) : pairing x (y + z) = pairing x y + pairing x z := by
  rw [← laws.swap (y + z) x, laws.addFirst, map_add, laws.swap, laws.swap]

lemma diagonalImaginaryPart (x : E) : (pairing x x).im = 0 := by
  have opposite := congrArg Complex.im (laws.swap x x)
  rw [Complex.conj_im] at opposite
  linarith
end Forms

abbrev p145_l14 (E : Type*) [AddCommGroup E] {K : Type*} [RCLike K] [Module K E]
    (scalars : K →+* ℂ) := {pairing : E → E → ℂ // IsInnerForm scalars pairing}
abbrev InnerStructures := @p145_l14

def complexCore {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm (RingHom.id ℂ) pairing) : InnerProductSpace.Core ℂ E where
  inner x y := pairing y x
  conj_inner_symm := laws.swap
  re_inner_nonneg := laws.nonnegative
  add_left x y z := secondSlotAdd laws z x y
  smul_left x y r := (p145_l08 laws r y x).2
  definite x := (laws.definite x).mp

def realCore {E : Type*} [AddCommGroup E] [Module ℝ E] {pairing : E → E → ℂ}
    (laws : IsInnerForm Complex.ofRealHom pairing) : InnerProductSpace.Core ℝ E where
  inner x y := (pairing y x).re
  conj_inner_symm x y := by
    change (pairing x y).re = (pairing y x).re
    rw [← laws.swap x y, Complex.conj_re]
  re_inner_nonneg := laws.nonnegative
  add_left x y z := by rw [secondSlotAdd laws, Complex.add_re]
  smul_left x y r := by
    change (pairing y (r • x)).re = r * (pairing y x).re
    rw [(p145_l08 laws r y x).2]
    simp
  definite x vanishes := (laws.definite x).mp (Complex.ext vanishes (diagonalImaginaryPart laws x))

end Copson.MetricSpaces.Chapter09
