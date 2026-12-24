import Tao.Analysis2.Chapter06.Contraction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Tao.Analysis1.Chapter10.MeanValue

/-! Examples 6.6.2 and Exercises 6.6.3–5 (PDF 147–148).
For distinct x and y on the unit segment, x+y lies strictly
between zero and two. Thus 1-x-y shrinks every nonzero chord
even though its absolute value can be arbitrarily close to one. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter01 Set Tao.Analysis1.Chapter10

theorem example_6_6_2_shift :
    Contraction dist (fun x : ℝ => x+1) ∧ ¬ StrictContraction dist (fun x : ℝ => x+1) := by
  refine ⟨fun x y => by simp,?_⟩
  rintro ⟨c,_,hc,h⟩
  have he := h 1 0
  norm_num [Real.dist_eq] at he
  linarith

abbrev ShiftIsNonstrict := example_6_6_2_shift

theorem p147_l13 : ¬ ∃ x, FixedPoint (fun t : ℝ => t+1) x := by
  rintro ⟨x,hx⟩
  change x+1 = x at hx
  linarith

abbrev ShiftHasNoFixedPoint := p147_l13

theorem example_6_6_2_half : StrictContraction dist (fun x : ℝ => x/2) := by
  refine ⟨1/2,by norm_num,by norm_num,fun x y => ?_⟩
  rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

abbrev HalvingStrict := example_6_6_2_half

def arch (x : ℝ) := x - x^2

theorem archMaps : MapsTo arch UnitSegment UnitSegment := by
  rintro x ⟨h₀,h₁⟩
  unfold arch
  exact ⟨by nlinarith,by nlinarith⟩

theorem archShrinks {x y : ℝ} (hx : x ∈ UnitSegment) (hy : y ∈ UnitSegment)
    (hne : x ≠ y) : |arch x-arch y| < |x-y| := by
  have he : arch x - arch y = (1-x-y)*(x-y) := by unfold arch; ring
  have hp : |1-x-y| < 1 := by
    rcases hx with ⟨hx,hx'⟩
    rcases hy with ⟨hy,hy'⟩
    rcases lt_or_gt_of_ne hne with h|h <;> rw [abs_lt] <;> constructor <;> linarith
  rw [he,abs_mul]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hne)) hp

def unitArch : UnitSegment → UnitSegment := fun x => ⟨arch x.val,archMaps x.property⟩

theorem example_6_6_2_arch : Contraction dist unitArch ∧ ¬ StrictContraction dist unitArch := by
  constructor
  · intro x y
    by_cases he : x.val = y.val
    · rw [Subtype.ext he]
      simp
    change dist (arch x.val) (arch y.val) ≤ dist x.val y.val
    rw [Real.dist_eq,Real.dist_eq]
    exact (archShrinks x.property y.property he).le
  · rintro ⟨c,hc,hc',h⟩
    let t := (1-c)/2
    have ht : 0 < t := by unfold t; linarith
    have ht' : t < 1-c := by unfold t; linarith
    have he := h ⟨t,ht.le,by linarith⟩ ⟨0,by norm_num [UnitSegment]⟩
    change dist (arch t) (arch 0) ≤ c * dist t 0 at he
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht] at he
    have hu := (le_abs_self _).trans he
    unfold arch at hu
    nlinarith

abbrev ArchIsNonstrict := example_6_6_2_arch

theorem example_6_6_2 :
    (Contraction dist (fun x : ℝ => x+1) ∧ ¬ StrictContraction dist (fun x : ℝ => x+1)) ∧
    StrictContraction dist (fun x : ℝ => x/2) ∧
    Contraction dist unitArch ∧ ¬ StrictContraction dist unitArch :=
  ⟨example_6_6_2_shift,example_6_6_2_half,example_6_6_2_arch⟩

abbrev ContractionExamples := example_6_6_2
abbrev exercise_6_6_5 := example_6_6_2
abbrev VerifyContractionExamples := exercise_6_6_5

theorem exercise_6_6_3 :
    ∃ f D : ℝ → ℝ, (∀ x, HasDerivAt f (D x) x) ∧ Continuous D ∧
      (∀ x ∈ UnitSegment, ∀ y ∈ UnitSegment, x ≠ y → |f x-f y| < |x-y|) ∧
      ∃ x ∈ UnitSegment, |D x| = 1 := by
  refine ⟨arch,fun x => 1-2*x,fun x => ?_,by fun_prop,
    fun _ hx _ hy => archShrinks hx hy,0,by norm_num [UnitSegment],by norm_num⟩
  change HasDerivAt ((fun t : ℝ => t) - (fun t : ℝ => t)^2) (1-2*x) x
  simpa using (hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2)

abbrev StrictChordInequalityUnitSlope := exercise_6_6_3

theorem exercise_6_6_4 :
    ∃ f : ℝ → ℝ, (∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, |f x - f y| ≤ c * |x-y|) ∧
      ∃ x ∈ Icc (-1:ℝ) 1, ¬ DifferentiableHere (Icc (-1) 1) f x := by
  refine ⟨fun x => |x|/2,⟨1/2,by norm_num,by norm_num,fun x _ y _ => ?_⟩,0,by norm_num,?_⟩
  · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_abs_sub_abs_le_abs_sub x y]
  · rintro ⟨L,h⟩
    have hd := (withinD h).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    apply not_differentiableAt_abs_zero
    simpa using (hd.mul_const 2).differentiableAt

abbrev NondifferentiableStrictContraction := exercise_6_6_4

end

end Tao.Analysis2.Chapter06
