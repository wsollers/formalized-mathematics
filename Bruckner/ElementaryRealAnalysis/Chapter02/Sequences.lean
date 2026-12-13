import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Set.Function
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# §2.2 · Sequences and elementary recursions (PDF 53–58)

Index `n` denotes position `n + 1`. In particular the plotted abscissa is
`n + 1`, not `n`, and the first partial sum contains one summand.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter
open Set (MapsTo)
open scoped Topology

noncomputable section

abbrev p053_l38 (α : Type*) := ℕ → α

abbrev ObjectSequence := p053_l38

abbrev definition_2_1 := p053_l38 ℝ

abbrev RealSequence := definition_2_1

theorem p055_l27 (x y : RealSequence) : x = y ↔ ∀ n, x n = y n := by
  exact funext_iff

abbrev SequenceDeterminedByTerms := p055_l27

def p055_l40 (x : RealSequence) (d : ℝ) : Prop := ∀ n, x (n + 1) = x n + d

abbrev ArithmeticProgression := p055_l40

theorem p055_l44 (x : RealSequence) (c d : ℝ) :
    (x 0 = c ∧ ArithmeticProgression x d) ↔ ∀ n : ℕ, x n = c + n * d := by
  constructor
  · rintro ⟨h₀, h⟩ n
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [h n, ih, Nat.cast_succ]
      ring
  · intro h
    refine ⟨by simpa using h 0, fun n => ?_⟩
    rw [h, h, Nat.cast_add, Nat.cast_one]
    ring

abbrev ArithmeticRecursionIffFormula := p055_l44

theorem p055_l28 (x : RealSequence) :
    (x 0 = 2 ∧ ∀ n, x (n + 1) = 2 + x n) ↔
      ∀ n : ℕ, x n = 2 * (n + 1 : ℝ) := by
  have he (n : ℕ) : (2 : ℝ) * (n + 1 : ℝ) = 2 + n * 2 := by ring
  simp_rw [he]
  rw [← p055_l44]
  constructor
  · rintro ⟨h₀, h⟩
    exact ⟨h₀, fun n => (h n).trans (add_comm _ _)⟩
  · rintro ⟨h₀, h⟩
    exact ⟨h₀, fun n => (h n).trans (add_comm _ _)⟩

abbrev PositiveEvenTerms := p055_l28

theorem p056_l07 (x : RealSequence) (d : ℝ) (h : ArithmeticProgression x d) :
    ∃ b : ℝ, ∀ n : ℕ, x n = d * (n + 1 : ℝ) + b := by
  refine ⟨x 0 - d, fun n => ?_⟩
  rw [(p055_l44 x (x 0) d).mp ⟨rfl, h⟩ n]
  ring

abbrev ArithmeticGraphIsAffine := p056_l07

def p056_l10 (x : RealSequence) (r : ℝ) : Prop := ∀ n, x (n + 1) = r * x n

abbrev GeometricProgression := p056_l10

theorem p056_l16 (x : RealSequence) (c r : ℝ) :
    (x 0 = c ∧ GeometricProgression x r) ↔ ∀ n : ℕ, x n = c * r ^ n := by
  constructor
  · rintro ⟨h₀, h⟩ n
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  · intro h
    refine ⟨by simpa using h 0, fun n => ?_⟩
    rw [h, h, pow_succ]
    ring

abbrev GeometricRecursionIffFormula := p056_l16

-- A zero ratio is allowed by the recurrence, but not by the graph claim.
theorem p056_l21_zero :
    ∃ x : RealSequence, x 0 = 1 ∧ GeometricProgression x 0 ∧
      ¬ ∃ b : ℝ, ∀ n : ℕ, x n = b * (0 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
  refine ⟨fun n => 1 * (0 : ℝ) ^ n, ?_, ?_, ?_⟩
  · simp
  · exact ((p056_l16 (fun n => 1 * (0 : ℝ) ^ n) 1 0).mpr (fun _ => rfl)).2
  · rintro ⟨b, hb⟩
    simpa using hb 0

abbrev ZeroRatioGraphObstruction := p056_l21_zero

theorem p056_l21_positive (x : RealSequence) (r : ℝ) (hr : 0 < r)
    (h : GeometricProgression x r) :
    ∃ b : ℝ, ∀ n : ℕ, x n = b * r ^ ((n + 1 : ℕ) : ℝ) := by
  refine ⟨x 0 / r, fun n => ?_⟩
  rw [(p056_l16 x (x 0) r).mp ⟨rfl, h⟩ n, Real.rpow_natCast, pow_succ',
    ← mul_assoc, div_mul_cancel₀ _ hr.ne']

abbrev PositiveRatioExponentialGraph := p056_l21_positive

theorem p056_l23 (c r : ℝ) (hc : 0 < c) (hr : 1 < r) :
    StrictMono (fun n : ℕ => c * r ^ n) ∧
      Tendsto (fun n : ℕ => c * r ^ n) atTop atTop := by
  exact ⟨fun _ _ h => mul_lt_mul_of_pos_left (pow_right_strictMono₀ hr h) hc,
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc⟩

abbrev GrowingGeometricProgression := p056_l23

theorem p056_l24 (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (h : r < 1) :
    StrictAnti (fun n : ℕ => c * r ^ n) ∧
      Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 0) := by
  refine ⟨fun _ _ hmn => mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hr h hmn) hc, ?_⟩
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h).const_mul c

abbrev ShrinkingGeometricProgression := p056_l24

abbrev p056_l30 {α : Type*} (f : α → α) (c : α) (n : ℕ) := f^[n] c

abbrev IteratedSequence := @p056_l30

theorem p057_l21 {α : Type*} (f : α → α) (D : Set α) (hD : MapsTo f D D)
    (c : α) (hc : c ∈ D) : ∀ n, p056_l30 f c n ∈ D := by
  exact fun n => hD.iterate n hc

abbrev InvariantDomainOfIteration := @p057_l21

theorem p057_l24 {α : Type*} (f : α → α) (c : α) (x : ℕ → α) :
    (x 0 = c ∧ ∀ n, x (n + 1) = f (x n)) ↔ x = p056_l30 f c := by
  constructor
  · rintro ⟨h₀, h⟩
    funext n
    induction n with
    | zero => exact h₀
    | succ n ih => exact (h n).trans ((congrArg f ih).trans (Function.iterate_succ_apply' f n c).symm)
  · rintro rfl
    exact ⟨rfl, fun n => Function.iterate_succ_apply' f n c⟩

abbrev IterationRecursionIff := @p057_l24

theorem p057_l22 (c d r : ℝ) (n : ℕ) :
    p056_l30 (fun x => x + d) c n = c + n * d ∧
      p056_l30 (fun x => r * x) c n = c * r ^ n := by
  constructor
  · exact (p055_l44 (p056_l30 (fun x => x + d) c) c d).mp
      ⟨rfl, fun k => Function.iterate_succ_apply' (fun x => x + d) k c⟩ n
  · exact (p056_l16 (p056_l30 (fun x => r * x) c) c r).mp
      ⟨rfl, fun k => Function.iterate_succ_apply' (fun x => r * x) k c⟩ n

abbrev TranslationAndDilationIterates := p057_l22

abbrev p057_l28 (x : RealSequence) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), x i

abbrev SequenceOfPartialSums := p057_l28

theorem p057_l36 (x s : RealSequence) :
    (s 0 = x 0 ∧ ∀ n, s (n + 1) = s n + x (n + 1)) ↔ s = SequenceOfPartialSums x := by
  constructor
  · rintro ⟨h₀, h⟩
    funext n
    induction n with
    | zero => simpa [SequenceOfPartialSums, p057_l28] using h₀
    | succ n ih => exact (h n).trans ((congrArg (· + x (n + 1)) ih).trans
        (Finset.sum_range_succ x (n + 1)).symm)
  · rintro rfl
    exact ⟨by simp [SequenceOfPartialSums, p057_l28], fun n => Finset.sum_range_succ x (n + 1)⟩

abbrev PartialSumRecursionIff := p057_l36

theorem p058_l04 (n : ℕ) :
    SequenceOfPartialSums (fun k => 1 / (k + 1 : ℝ)) n = (harmonic (n + 1) : ℝ) := by
  simp [SequenceOfPartialSums, p057_l28, harmonic, one_div]

abbrev HarmonicPartialSum := p058_l04

def p058_l09 (i : ℕ) : ℝ :=
  let n := i + 1
  if n % 3 = 0 then 1 else if n % 3 = 1 then (n : ℝ) else -((2 : ℝ) ^ n)

abbrev ResidueSequence := p058_l09

theorem example_2_2 :
    List.map ResidueSequence (List.range 9) = [1, -4, 1, 4, -32, 1, 7, -256, 1] := by
  change [p058_l09 0, p058_l09 1, p058_l09 2, p058_l09 3, p058_l09 4, p058_l09 5,
    p058_l09 6, p058_l09 7, p058_l09 8] = _
  norm_num [p058_l09]

abbrev ThreeResidueClasses := example_2_2

end
end Bruckner.ElementaryRealAnalysis.Chapter02
