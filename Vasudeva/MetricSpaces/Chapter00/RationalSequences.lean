import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set

def definition_0_9_1 (x : ℕ → ℚ) := ∃ K : ℚ, ∀ n, |x n| ≤ K
abbrev RationalBounded := definition_0_9_1

theorem definition_0_9_2 (x : ℕ → ℚ) :
    IsCauSeq abs x ↔ ∀ ε > 0, ∃ start, ∀ m ≥ start, ∀ n ≥ start, |x m - x n| < ε := by
  refine ⟨fun cauchy _ positive => cauchy.cauchy₂ positive, ?_⟩
  intro close ε positive
  obtain ⟨start, tail⟩ := close ε positive
  exact ⟨start, fun n later => tail n later start le_rfl⟩
abbrev RationalCauchyTest := definition_0_9_2

def definition_0_9_3 (x : ℕ → ℚ) (limit : ℚ) :=
  ∀ ε > 0, ∃ start, ∀ n ≥ start, |x n - limit| < ε
abbrev RationalLimit := definition_0_9_3

theorem p021_l08 {x : ℕ → ℚ} {q : ℚ} (tends : RationalLimit x q) : IsCauSeq abs x :=
  CauSeq.of_near x (CauSeq.const abs q) tends
abbrev RationalLimitIsCauchy := @p021_l08

theorem p021_l09 {x : ℕ → ℚ} (cauchy : IsCauSeq abs x) : RationalBounded x := by
  obtain ⟨K, bound⟩ := cauchy.bounded
  exact ⟨K, fun n => (bound n).le⟩
abbrev RationalCauchyBound := @p021_l09

theorem p021_l10 {x : ℕ → ℚ} {q : ℚ} (tends : RationalLimit x q) : RationalBounded x :=
  p021_l09 (p021_l08 tends)
abbrev ConvergentRationalBound := @p021_l10

theorem p021_l11 {x : ℕ → ℚ} {q r : ℚ} (first : RationalLimit x q)
    (second : RationalLimit x r) : q = r := by
  let sequence : CauSeq ℚ abs := ⟨x, p021_l08 first⟩
  have left : sequence ≈ CauSeq.const abs q := first
  have right : sequence ≈ CauSeq.const abs r := second
  exact CauSeq.const_equiv.mp (Setoid.trans (Setoid.symm left) right)
abbrev UniqueRationalLimit := @p021_l11

abbrev p021_l13 := CauSeq ℚ abs
abbrev RationalCauchy := p021_l13

theorem definition_0_9_4 (x y : RationalCauchy) :
    x ≈ y ↔ RationalLimit (fun n => |x n - y n|) 0 := by
  unfold RationalLimit definition_0_9_3
  simp only [sub_zero, abs_abs]
  rfl
abbrev VanishingRationalDifference := definition_0_9_4

theorem p021_l16 : Equivalence (fun x y : RationalCauchy => x ≈ y) :=
  ⟨Setoid.refl, Setoid.symm, Setoid.trans⟩
abbrev RationalEquivalenceLaws := p021_l16

theorem p021_l36 (x y : RationalCauchy) : {z | z ≈ x} = {z | z ≈ y} ↔ x ≈ y := by
  change ((fun z : RationalCauchy => z ≈ x) = (fun z : RationalCauchy => z ≈ y)) ↔ x ≈ y
  constructor
  · intro equal
    exact (congrFun equal x).mp (Setoid.refl x)
  · intro same
    funext z
    apply propext
    exact ⟨fun related => Setoid.trans related same,
      fun related => Setoid.trans related (Setoid.symm same)⟩
abbrev EqualRationalClasses := p021_l36

theorem proposition_0_9_5 (x : RationalCauchy) (q : ℚ) :
    RationalLimit x q ↔ x ≈ CauSeq.const abs q := Iff.rfl
abbrev ConstantClassCriterion := proposition_0_9_5

theorem proposition_0_9_6 (x y : RationalCauchy) :
    IsCauSeq abs (fun n => x n + y n) ∧ IsCauSeq abs (fun n => x n * y n) :=
  ⟨(x + y).isCauSeq, (x * y).isCauSeq⟩
abbrev CauchySumAndProduct := proposition_0_9_6

theorem proposition_0_9_7 {x y x' y' : RationalCauchy} (first : x ≈ x') (second : y ≈ y') :
    x + y ≈ x' + y' ∧ x * y ≈ x' * y' :=
  ⟨CauSeq.add_equiv_add first second, CauSeq.mul_equiv_mul first second⟩
abbrev ArithmeticOnRepresentatives := @proposition_0_9_7

theorem p023_l39 {x : RationalCauchy} (nonzero : ¬ RationalLimit x 0) :
    ∃ δ > 0, ∃ start, ∀ n ≥ start, δ ≤ |x n| := by
  apply CauSeq.abv_pos_of_not_limZero (f := x)
  intro zero
  apply nonzero
  simpa only [RationalLimit, definition_0_9_3, sub_zero] using (show
    ∀ ε > 0, ∃ start, ∀ n ≥ start, |x n| < ε from zero)
abbrev EventuallyAwayFromZero := @p023_l39

theorem proposition_0_9_8 {x : RationalCauchy} (nonzero : ¬ RationalLimit x 0) :
    ∃ (start : ℕ) (y : RationalCauchy),
      (∀ n, y n = if n < start then 1 else 1 / x n) ∧
      (∀ n ≥ start, x n * y n = 1) ∧ RationalLimit (fun n => |x n * y n - 1|) 0 := by
  obtain ⟨δ, positive, start, bound⟩ := p023_l39 nonzero
  have notNull : ¬ CauSeq.LimZero x := by
    intro null
    obtain ⟨index, small⟩ := null δ positive
    exact (small _ (le_max_right start index)).not_ge (bound _ (le_max_left _ _))
  let reciprocal := fun n => if n < start then (1 : ℚ) else 1 / x n
  have cauchy : IsCauSeq abs reciprocal := by
    apply CauSeq.of_near reciprocal (CauSeq.inv x notNull)
    intro ε tolerance
    refine ⟨start, fun n later => ?_⟩
    simpa [reciprocal, if_neg (not_lt.mpr later), CauSeq.inv_apply, one_div] using tolerance
  have product : ∀ n ≥ start, x n * reciprocal n = 1 := by
    intro n later
    have nz := abs_pos.mp (positive.trans_le (bound n later))
    simp [reciprocal, if_neg (not_lt.mpr later), one_div, nz]
  refine ⟨start, ⟨reciprocal, cauchy⟩, fun _ => rfl, product, ?_⟩
  change RationalLimit (fun n => |x n * reciprocal n - 1|) 0
  intro ε tolerance
  exact ⟨start, fun n later => by simpa [product n later] using tolerance⟩
abbrev ReciprocalAfterFinitePrefix := @proposition_0_9_8

end Vasudeva.MetricSpaces.Chapter00
