import Copson.MetricSpaces.Chapter01.Chords
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Function Set Matrix Copson.MetricSpaces.Chapter01
namespace Copson.MetricSpaces.Chapter08

private def project (u v : ℂ) : ExtendedPlane := if v = 0 then none else some (u / v)

def p116_l07 (a b c d : ℂ) : ExtendedPlane → ExtendedPlane
  | none => project a c
  | some z => project (a*z+b) (c*z+d)
abbrev Homography := p116_l07

variable {a b c d : ℂ}

private lemma project_rescale {s : ℂ} (nonzero : s ≠ 0) (u v : ℂ) :
    project (s*u) (s*v) = project u v := by
  simp [project, nonzero, mul_div_mul_left _ _ nonzero]

private lemma undoProject (regular : a*d-b*c ≠ 0) :
    LeftInverse (Homography d (-b) (-c) a) (Homography a b c d) := by
  have undo (u v : ℂ) (valid : u ≠ 0 ∨ v ≠ 0) :
      Homography d (-b) (-c) a (project (a*u+b*v) (c*u+d*v)) = project u v := by
    let top := a*u+b*v
    let bot := c*u+d*v
    have identity : project (d*top + -b*bot) (-c*top + a*bot) = project u v := by
      convert project_rescale regular u v using 2 <;> unfold top bot <;> ring
    change Homography _ _ _ _ (project top bot) = _
    by_cases pole : bot = 0
    · by_cases vanishes : top = 0
      · unfold top at vanishes
        unfold bot at pole
        have numerator : (a*d-b*c)*u = 0 := by
          linear_combination d * vanishes - b * pole
        have denominator : (a*d-b*c)*v = 0 := by
          linear_combination -c * vanishes + a * pole
        exact (valid.elim (fun h => h ((mul_eq_zero.mp numerator).resolve_left regular))
          (fun h => h ((mul_eq_zero.mp denominator).resolve_left regular))).elim
      · rw [pole, mul_zero, add_zero, mul_zero, add_zero, mul_comm d, mul_comm (-c),
          project_rescale vanishes] at identity
        simpa [project, pole, Homography, p116_l07] using identity
    · rw [show project top bot = some (top/bot) by simp [project, pole]]
      change project _ _ = _
      rw [← project_rescale pole, ← identity]
      congr 1 <;> field_simp <;> ring
  intro point
  cases point with
  | none => simpa [Homography, p116_l07, project] using undo 1 0 (Or.inl one_ne_zero)
  | some z => simpa [Homography, p116_l07, project] using undo z 1 (Or.inr one_ne_zero)

theorem p116_l11 (regular : a*d-b*c ≠ 0) : Bijective (Homography a b c d) := by
  have reverse : d*a - (-b)*(-c) ≠ 0 := by simpa [mul_comm d] using regular
  exact ⟨(undoProject regular).injective, LeftInverse.surjective
    (by simpa using undoProject reverse :
      LeftInverse (Homography a b c d) (Homography d (-b) (-c) a))⟩
abbrev HomographyBijection := @p116_l11

abbrev p116_l12 := @IsFixedPt
abbrev FixedPoint := @p116_l12

theorem p116_l14 (regular : a*d-b*c ≠ 0) (z : ℂ) :
    IsFixedPt (Homography a b c d) (some z) ↔ c*z^2 + (d-a)*z-b = 0 := by
  simp only [IsFixedPt, Homography, p116_l07, project]
  split_ifs with pole
  · simp only [reduceCtorEq, false_iff]
    intro root
    apply regular
    linear_combination c * root + (a - c*z) * pole
  · rw [Option.some.injEq, div_eq_iff pole]
    constructor <;> intro equation <;> linear_combination -equation
abbrev FiniteFixedPointEquation := @p116_l14

theorem p116_l16 : IsFixedPt (Homography a b c d) none ↔ c = 0 := by
  simp [IsFixedPt, Homography, p116_l07, project]
abbrev InfinityFixedCriterion := @p116_l16

theorem p116_l13_counterexample :
    (1:ℂ)*1-1*0 ≠ 0 ∧ IsFixedPt (Homography 1 1 0 1) none ∧
    ∀ point, IsFixedPt (Homography 1 1 0 1) point → point = none := by
  refine ⟨by norm_num, p116_l16.mpr rfl, ?_⟩
  rintro (_ | z) fixed
  · rfl
  · have := (p116_l14 (a := 1) (b := 1) (c := 0) (d := 1) (by norm_num) z).mp fixed
    norm_num at this
abbrev TranslationHasOnlyInfinity := p116_l13_counterexample

-- `nonAffine` added and the points may coincide, because of Errata Copson-037.
theorem p116_l13_corrected (regular : a*d-b*c ≠ 0) (nonAffine : c ≠ 0) :
    ∃ u v : ℂ, ∀ point, IsFixedPt (Homography a b c d) point ↔
      point = some u ∨ point = some v := by
  obtain ⟨s, root⟩ := IsAlgClosed.exists_pow_nat_eq (discrim c (d-a) (-b)) zero_lt_two
  refine ⟨(-(d-a)+s)/(2*c), (-(d-a)-s)/(2*c), ?_⟩
  rintro (_ | z)
  · simp [p116_l16, nonAffine]
  · rw [p116_l14 regular]
    simpa [sq, sub_eq_add_neg] using quadratic_eq_zero_iff nonAffine
      (show discrim c (d-a) (-b) = s*s by rw [← sq, root]) z
abbrev QuadraticPairWithMultiplicity := @p116_l13_corrected

theorem p116_l16_affine (regular : a*d ≠ 0) (z : ℂ) :
    IsFixedPt (Homography a b 0 d) (some z) ↔
      (d = a ∧ b = 0) ∨ (d ≠ a ∧ z = b/(d-a)) := by
  rw [p116_l14 (by simpa using regular)]
  by_cases equal : d = a
  · simp [equal]
  · simp [equal, eq_div_iff (sub_ne_zero.mpr equal), sub_eq_zero, mul_comm z]
abbrev AffineFiniteFixedPoints := @p116_l16_affine

theorem p116_l17 {P : Type*} (coordinates : P ≃ ExtendedPlane) (point : P) :
    IsFixedPt (coordinates.symm ∘ Homography a b c d ∘ coordinates) point ↔
      IsFixedPt (Homography a b c d) (coordinates point) := by
  simp [IsFixedPt, Equiv.symm_apply_eq]
abbrev UnitedPointsInCoordinates := @p116_l17

theorem p116_l20 (f : ℂ → ℂ) (z : ℂ) :
    IsFixedPt (fun w => w + f w) z ↔ f z = 0 := by simp [IsFixedPt]
abbrev ZeroAsFixedPoint := p116_l20

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (rhs : Fin n → ℂ)

theorem p116_l24 (x : Fin n → ℂ) : A *ᵥ x = rhs ↔
    ∀ i, ∑ j, A i j * x j = rhs i := funext_iff
abbrev ColumnSystem := @p116_l24

theorem p117_l05 (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) ℂ) i j = if i = j then 1 else 0 := one_apply
abbrev IdentityEntries := @p117_l05

theorem p117_l08 (x : Fin n → ℂ) :
    IsFixedPt (fun y => (1-A) *ᵥ y + rhs) x ↔ A *ᵥ x = rhs := by
  simp only [IsFixedPt, sub_mulVec, one_mulVec, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  simp [eq_comm]
abbrev LinearResidualFixedPoint := @p117_l08

theorem p117_l10 (regular : IsUnit A) : ∃! x, IsFixedPt (fun y => (1-A) *ᵥ y + rhs) x := by
  simp_rw [p117_l08]
  obtain ⟨x, solves⟩ := mulVec_surjective_iff_isUnit.mpr regular rhs
  exact ⟨x, solves, fun _ other => mulVec_injective_iff_isUnit.mpr regular (other.trans solves.symm)⟩
abbrev RegularSystemUnique := @p117_l10

theorem p117_l11 (singular : ¬ IsUnit A) :
    let solutions := {x | IsFixedPt (fun y => (1-A) *ᵥ y + rhs) x}
    solutions = ∅ ∨ solutions.Infinite := by
  simp only [p117_l08]
  by_cases solvable : ∃ x, A *ᵥ x = rhs
  · obtain ⟨x, solves⟩ := solvable
    obtain ⟨u, v, equal, different⟩ := not_injective_iff.mp
      (mt mulVec_injective_iff_isUnit.mp singular)
    have kernel : A *ᵥ (u-v) = 0 := by rw [mulVec_sub, equal, sub_self]
    have inject : Injective (fun r : ℂ => x + r • (u-v)) :=
      fun _ _ same => smul_left_injective ℂ (sub_ne_zero.mpr different) (add_left_cancel same)
    right
    apply (infinite_range_of_injective inject).mono
    rintro _ ⟨r, rfl⟩
    simp [mulVec_add, mulVec_smul, kernel, solves]
  · left
    exact eq_empty_of_forall_notMem fun x belongs => solvable ⟨x, belongs⟩
abbrev SingularSystemAlternatives := @p117_l11

end Copson.MetricSpaces.Chapter08
