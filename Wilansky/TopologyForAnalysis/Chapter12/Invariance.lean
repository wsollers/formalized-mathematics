import Wilansky.TopologyForAnalysis.Chapter12.Lengths

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Chapter02
variable {G : Type*} [Group G] {d : G → G → ℝ} {p : G → ℝ}

def InverseInvariant (d : G → G → ℝ) := ∀ x y, d x⁻¹ y⁻¹ = d x y
def CentralLength (p : G → ℝ) := ∀ a x, p (a*x*a⁻¹) = p x

theorem problem_12_1_10_b (metric : IsSemimetric d) :
    BiInvariant d ↔ LeftInvariant d ∧ InverseInvariant d := by
  constructor
  · rintro ⟨left,right⟩
    refine ⟨left,fun x y => ?_⟩
    calc
      d x⁻¹ y⁻¹ = d (x*x⁻¹*y) (x*y⁻¹*y) := ((right y _ _).trans (left x _ _)).symm
      _ = d x y := by simpa using metric.symmetric y x
  rintro ⟨left,inverse⟩
  refine ⟨left,(problem_12_1_8_a d).mp ?_⟩
  intro a x y
  simp only [inverse,left]
abbrev BothSidesIffLeftAndInversion := @problem_12_1_10_b -- 268:21-23

theorem problem_12_1_10_c (metric : IsSemimetric d) :
    BiInvariant d ↔ RightInvariant d ∧ InverseInvariant d := by
  refine ⟨fun both => ⟨both.2,((problem_12_1_10_b metric).mp both).2⟩,?_⟩
  rintro ⟨right,inverse⟩
  refine ⟨fun a x y => ?_,right⟩
  rw [← inverse (a*x),← inverse x,mul_inv_rev,mul_inv_rev,right]
abbrev BothSidesIffRightAndInversion := @problem_12_1_10_c -- 268:23-24

theorem problem_12_1_10_d (d : G → G → ℝ) :
    BiInvariant d ↔ LeftInvariant d ∧ ∀ a x y, d (a*x*a⁻¹) (a*y*a⁻¹) = d x y := by
  refine ⟨fun both => ⟨both.1,fun a x y => (both.2 _ _ _).trans (both.1 a x y)⟩,?_⟩
  rintro ⟨left,inner⟩
  refine ⟨left,fun a x y => ?_⟩
  simpa [mul_assoc] using (left a (a⁻¹*x*a⁻¹⁻¹) (a⁻¹*y*a⁻¹⁻¹)).trans (inner a⁻¹ x y)
abbrev BothSidesIffLeftAndConjugation := @problem_12_1_10_d -- 268:24-25

theorem problem_12_1_11_f (p : G → ℝ) : BiInvariant (LeftDistance p) ↔ CentralLength p := by
  constructor
  · intro both a x
    simpa [LeftDistance,p258_l45,mul_assoc] using both.2 a⁻¹ 1 x
  intro central
  exact ⟨example_12_1_2 p, fun a x y => by
    simpa [LeftDistance,p258_l45,mul_assoc] using central a⁻¹ (x⁻¹*y)⟩
abbrev TranslationInvarianceIffCentralLength := @problem_12_1_11_f -- 268:26-29

theorem problem_12_1_11_e (p : G → ℝ) :
    BiInvariant (LeftDistance p) ↔ ∀ x y, p (x*y) = p (y*x) := by
  rw [problem_12_1_11_f]
  exact ⟨fun central x y => by simpa [mul_assoc] using central x (y*x),
    fun cyclic a x => by simpa [mul_assoc] using cyclic (a*x) a⁻¹⟩
abbrev TranslationInvarianceIffCyclicLength := @problem_12_1_11_e -- 268:26-28

theorem problem_12_1_12_g (metric : IsSemimetric d) :
    BiInvariant d ↔ ∀ a b x y, d (a*x) (b*y) ≤ d a b + d x y := by
  refine ⟨fun both a b x y => ?_,fun contract => ?_⟩
  · simpa only [both.1,both.2] using metric.triangle (a*x) (b*x) (b*y)
  have left (a x y : G) : d (a*x) (a*y) ≤ d x y := by
    simpa [metric.diagonal] using contract a a x y
  have right (a x y : G) : d (x*a) (y*a) ≤ d x y := by
    simpa [metric.diagonal] using contract x y a a
  exact ⟨fun a x y => le_antisymm (left a x y) (by simpa using left a⁻¹ (a*x) (a*y)),
    fun a x y => le_antisymm (right a x y) (by simpa using right a⁻¹ (x*a) (y*a))⟩
abbrev TranslationInvarianceIffProductEstimate := @problem_12_1_12_g -- 268:30-42

theorem problem_12_1_12_h (length : LengthLaws p) :
    BiInvariant (LeftDistance p) ↔ ∀ a b c d, p (a*b*c*d) ≤ p (b*c) + p (a*d) := by
  rw [problem_12_1_11_e]
  constructor
  · intro cyclic a b c d
    rw [show a*b*c*d = a*(b*c*d) by group,cyclic]
    simpa [mul_assoc,cyclic d a] using length.triangle (b*c) (d*a)
  intro four
  have lower (x y : G) : p (x*y) ≤ p (y*x) := by
    simpa [length.unit] using four y⁻¹ y x y
  exact fun x y => le_antisymm (lower x y) (lower y x)
abbrev TranslationInvarianceIffFourFactorBound := @problem_12_1_12_h -- 268:31-42

def definition_12_1_1 (D : G → G → ℝ) :=
  ∃ d : G → G → ℝ, IsSemimetric d ∧ LeftInvariant d ∧ ∀ x y, D x y = d x y + d x⁻¹ y⁻¹
abbrev BilateralSemimetric := @definition_12_1_1 -- 264:10-11

theorem p264_l12 (metric : IsSemimetric d) (left : LeftInvariant d) (x y : G) :
    (d (x⁻¹*y) 1 + d ((x⁻¹*y)⁻¹) (1 : G)⁻¹) / 2 = d x y := by
  rw [inv_one, (p259_l27 left metric).inverse, p259_l26 left metric]
  ring
abbrev RecoverLeftDistanceFromBilateral := @p264_l12 -- 264:12-17

theorem p264_l23 {D : G → G → ℝ} (bilateral : BilateralSemimetric D) (x y : G) :
    D x y = D (x⁻¹*y) 1 / 2 + D (x*y⁻¹) 1 / 2 := by
  obtain ⟨d,metric,left,formula⟩ := bilateral
  rw [formula,formula,formula,p264_l12 metric left]
  simpa using congrArg (d x y + ·) (p264_l12 metric left x⁻¹ y⁻¹).symm
abbrev BilateralDistanceFromTwoRadii := @p264_l23 -- 264:21-24

theorem problem_12_1_101 (left : LeftInvariant d) (notRight : ¬ RightInvariant d) :
    let D := fun x y => d x y + d x⁻¹ y⁻¹
    ¬ LeftInvariant D ∧ ¬ RightInvariant D := by
  intro D
  have reflected : RightInvariant (fun x y => d x⁻¹ y⁻¹) := by
    intro a x y
    simp [left]
  constructor
  · intro fixed
    apply notRight
    apply (problem_12_1_8_a d).mp
    intro a x y
    exact add_left_cancel (by simpa only [D,left] using fixed a x y :
      d x y + d (a*x)⁻¹ (a*y)⁻¹ = d x y + d x⁻¹ y⁻¹)
  intro fixed
  apply notRight
  intro a x y
  have same := fixed a x y
  dsimp [D] at same
  rw [reflected a x y] at same
  exact add_right_cancel same
abbrev BilateralSumCanLoseBothInvariances := @problem_12_1_101 -- 269:38-42

end Wilansky.TopologyForAnalysis.Chapter12
