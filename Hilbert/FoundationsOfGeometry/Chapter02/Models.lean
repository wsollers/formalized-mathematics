import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Hilbert.FoundationsOfGeometry.Chapter02

def p022_l10 : Set ℝ :=
  {x | ∀ K : Subfield ℝ, (∀ y ∈ K, Real.sqrt (1 + y ^ 2) ∈ K) → x ∈ K}
abbrev ConstructionDomain := p022_l10

def p022_l17 {K : Type*} [Field K] (u v w : K) (point : K × K) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ u * point.1 + v * point.2 + w = 0
abbrev OnCoordinateLine := @p022_l17

theorem p022_l35 (x y X Y a b : ℝ) :
    ((x + a) - (X + a)) ^ 2 + ((y + b) - (Y + b)) ^ 2 = (x - X) ^ 2 + (y - Y) ^ 2 := by
  ring
abbrev TranslationPreservesSquaredDistance := p022_l35

theorem p023_l03 (a b x y : ℝ) (nonzero : 0 < a ^ 2 + b ^ 2) :
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    (a / r * x - b / r * y) ^ 2 + (b / r * x + a / r * y) ^ 2 = x ^ 2 + y ^ 2 := by
  dsimp only
  have positive := Real.sqrt_pos.2 nonzero
  calc
    _ = ((a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) ^ 2) * (x ^ 2 + y ^ 2) := by
      field_simp
      ring
    _ = _ := by rw [Real.sq_sqrt nonzero.le, div_self nonzero.ne', one_mul]
abbrev RotationPreservesSquaredNorm := p023_l03

theorem p023_l22_counterexample :
    Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) ≠ (-1) * Real.sqrt (1 + (0 / (-1)) ^ 2) := by
  norm_num
abbrev NegativeFirstCoordinateObstruction := p023_l22_counterexample

theorem p023_l22_corrected (a b : ℝ) (nonzero : a ≠ 0) :
    Real.sqrt (a ^ 2 + b ^ 2) = |a| * Real.sqrt (1 + (b / a) ^ 2) := by
  have factor : a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) := by field_simp
  rw [factor, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
abbrev FactorRadiusWithAbsoluteValue := p023_l22_corrected

theorem p023_l30 {a b : ℝ} (first : a ∈ p022_l10) (second : b ∈ p022_l10) :
    Real.sqrt (a ^ 2 + b ^ 2) ∈ p022_l10 := by
  intro K closed
  have absMem (x : ℝ) (member : x ∈ K) : |x| ∈ K := by
    rcases le_total 0 x with nonneg | nonpos
    · rwa [abs_of_nonneg nonneg]
    · rw [abs_of_nonpos nonpos]
      exact K.neg_mem member
  by_cases zero : a = 0
  · rw [zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
    exact absMem b (second K closed)
  rw [p023_l22_corrected a b zero]
  exact K.mul_mem (absMem a (first K closed))
    (closed _ (K.div_mem (second K closed) (first K closed)))
abbrev ConstructionDomainContainsRadius := @p023_l30

def chord (slope : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.2 = slope * p.1 + 1/2}

theorem p024_l30 :
    chord 0 ≠ chord (1/4) ∧ (0, 1/2) ∈ chord 0 ∩ chord (1/4) ∧
      ∀ point ∈ chord 0 ∪ chord (1/4), point.2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro same
    have witness : ((1/4, 1/2) : ℝ × ℝ) ∈ chord 0 := by norm_num [chord]
    rw [same] at witness
    norm_num [chord] at witness
  · norm_num [chord]
  · rintro ⟨x,y⟩ (flat | tilted) zero
    · change y = 0 at zero
      change x ^ 2 + y ^ 2 < 1 ∧ y = 0 * x + 1/2 at flat
      linarith [flat.2]
    · change y = 0 at zero
      change x ^ 2 + y ^ 2 < 1 ∧ y = 1/4 * x + 1/2 at tilted
      have hx : x = -2 := by linarith [tilted.2]
      norm_num [hx, zero] at tilted
abbrev TwoChordsAvoidDiameter := p024_l30

def p025_l14 (x y z : ℝ) : ℝ := Real.sqrt ((x + y) ^ 2 + y ^ 2 + z ^ 2)
abbrev ShearedLength := p025_l14

theorem p025_l25 (x y z t : ℝ) (forward : 0 ≤ t) :
    p025_l14 (t*x) (t*y) (t*z) = t * p025_l14 x y z := by
  unfold p025_l14
  rw [show (t*x+t*y)^2 + (t*y)^2 + (t*z)^2 = t^2 * ((x+y)^2+y^2+z^2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq forward]
abbrev ShearedLengthOfLineStep := p025_l25

theorem p026_l05 (x y z s t : ℝ) (first : 0 ≤ s) (second : 0 ≤ t) :
    p025_l14 ((s+t)*x) ((s+t)*y) ((s+t)*z) =
      p025_l14 (s*x) (s*y) (s*z) + p025_l14 (t*x) (t*y) (t*z) := by
  rw [p025_l25 _ _ _ _ (add_nonneg first second), p025_l25 _ _ _ _ first,
    p025_l25 _ _ _ _ second, add_mul]
abbrev AdjacentShearedLengthsAdd := p026_l05

theorem p026_l07 :
    (1/2 : ℝ) * (-1/2) + (-1/2) * (-1/2) = 0 ∧
    (-1/2 : ℝ) * (-1/2) + (1/2) * (-1/2) = 0 ∧
    p025_l14 (1/2) (-1/2) 0 = p025_l14 (-1/2) (1/2) 0 ∧
    p025_l14 1 0 0 ≠ p025_l14 0 1 0 := by
  have different : (1 : ℝ) ≠ Real.sqrt 2 := by
    intro same
    have square := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← same] at square
    norm_num at square
  norm_num [p025_l14, different]
abbrev EqualLegsAndRightAnglesButDifferentBases := p026_l07

open Filter

def p027_l14 (f g : ℝ → ℝ) : Prop := ∀ᶠ t in atTop, f t < g t
abbrev EventuallySmaller := p027_l14

theorem p027_l21 {f g : ℝ → ℝ} (smaller : p027_l14 f g) (h : ℝ → ℝ) :
    p027_l14 (fun t => f t + h t) (fun t => g t + h t) :=
  Filter.Eventually.mono smaller fun t strict => by dsimp; linarith
abbrev TranslateEventualInequality := @p027_l21

theorem p027_l23 {f g h : ℝ → ℝ} (smaller : p027_l14 f g)
    (positive : p027_l14 (fun _ => 0) h) :
    p027_l14 (fun t => f t * h t) (fun t => g t * h t) :=
  Filter.Eventually.mono (Filter.Eventually.and smaller positive) fun _ both =>
    mul_lt_mul_of_pos_right both.1 both.2
abbrev MultiplyEventualInequalityByPositive := @p027_l23

theorem p027_l25 (n : ℕ) : p027_l14 (fun _ => n) id :=
  eventually_gt_atTop (n : ℝ)
abbrev ParameterExceedsEachNatural := p027_l25

end Hilbert.FoundationsOfGeometry.Chapter02
