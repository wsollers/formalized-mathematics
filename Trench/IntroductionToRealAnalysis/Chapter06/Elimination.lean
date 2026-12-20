import Trench.IntroductionToRealAnalysis.Chapter06.GraphData

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Real

theorem exercise_6_4_1_a (x y u v : ℝ) :
    (u+v+x-y = 0 ∧ u-v+2*x-3*y = 0) ↔
    u = (-3*x+4*y)/2 ∧ v = (x-2*y)/2 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise_6_4_1_b (x y u v w : ℝ) :
    (u-v+w+3*x+2*y = 0 ∧ -u+v+w-x+y = 0 ∧ u+v-w+y = 0) ↔
    u = -(3*x+3*y)/2 ∧ v = (x-2*y)/2 ∧ w = -(2*x+3*y)/2 := by
  constructor <;> rintro ⟨h,k,l⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem exercise_6_4_1_c (x y u v : ℝ) :
    (3*u+v+y = sin x ∧ u+2*v+x = sin y) ↔
    u = (2*(sin x-y)-(sin y-x))/5 ∧ v = (3*(sin y-x)-(sin x-y))/5 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise_6_4_1_d (x y z u v w : ℝ) :
    (2*u+2*v+w+2*x+2*y+z = 0 ∧ u-v+2*w+x-y+2*z = 0 ∧
      3*u+2*v-w+3*x+2*y-z = 0) ↔ u = -x ∧ v = -y ∧ w = -z := by
  constructor <;> rintro ⟨h,k,l⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

def five (x y z u v : ℝ) := x+2*y+3*z+u+6*v = 0 ∧ 2*x+4*y+z+2*u+2*v = 0

theorem exercise_6_4_14 (x y z u v : ℝ) :
    (five x y z u v ↔ x = -2*y-u ∧ z = -2*v) ∧
    (five x y z u v ↔ x = -2*y-u ∧ v = -z/2) ∧
    (five x y z u v ↔ y = -(x+u)/2 ∧ z = -2*v) ∧
    (five x y z u v ↔ y = -(x+u)/2 ∧ v = -z/2) ∧
    (five x y z u v ↔ u = -x-2*y ∧ z = -2*v) ∧
    (five x y z u v ↔ u = -x-2*y ∧ v = -z/2) ∧
    (five x y z u v → ∀ t : ℝ, five (x+2*t) (y-t) z u v ∧
      five (x+t) y z (u-t) v ∧ five x (y+t) z (u-2*t) v ∧ five x y (z+2*t) u (v-t)) := by
  unfold five
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | intro h t; obtain ⟨a,b⟩ := h; repeat' first | constructor | linarith
    | constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem answer_6_4_6_c_counterexample (u : ℝ) : 1-exp u*sin (π/2+π/2) ≠ 0 := by
  simp [show π/2+π/2=π by ring]

theorem p436_l03 {x u v a b : ℝ} (h : 4*u*v ≠ 1)
    (e : 2*x+2*u*a+b = 0) (f : 6*x^2+a+2*v*b = 0) :
    a = (6*x^2-4*x*v)/(4*u*v-1) ∧ b = (2*x-12*x^2*u)/(4*u*v-1) := by
  have n := sub_ne_zero.mpr h
  constructor <;> apply (eq_div_iff n).mpr
  · linear_combination 2*v*e - f
  · linear_combination 2*u*f - e

theorem p439_l31 {x y z a b : ℝ} (h : 2+x*z^2 ≠ 0)
    (e : 6*a+6+12*z^2*b = 0) (f : -2*x*a-2*y+8*b = 0) :
    a = -(2+y*z^2)/(2+x*z^2) ∧ b = (y-x)/(4+2*x*z^2) := by
  constructor
  · apply (eq_div_iff h).mpr; linear_combination e/3 - z^2*f/2
  · apply (eq_div_iff (by intro j; apply h; linarith : 4+2*x*z^2 ≠ 0)).mpr; linear_combination x*e/6 + f/2

abbrev SolveSumAndDifferenceBlock := @exercise_6_4_1_a -- 441:4-25
abbrev SolveThreeByTwoBlock := @exercise_6_4_1_b -- 441:26-30
abbrev SolveBlockWithSineOffsets := @exercise_6_4_1_c -- 441:31-33
abbrev MatchingUnknownAndParameterBlocks := @exercise_6_4_1_d -- 441:34-37
abbrev SixIndependentPairsAndFourFreeDirections := @exercise_6_4_14 -- 443:18-23
abbrev NoHeightAtTwoRightAngles := @answer_6_4_6_c_counterexample -- 573:191-191
abbrev CramerSlopesForThePairedQuadrics := @p436_l03 -- 436:3-39
abbrev SlopeAlongTheCubicIntersection := @p439_l31 -- 439:31-73

end Trench.IntroductionToRealAnalysis.Chapter06
