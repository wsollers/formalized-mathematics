import Zorich.MathematicalAnalysis2.Chapter10.SharpTimeSupports
import Zorich.MathematicalAnalysis2.Chapter10.SplitCotangents

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 113:25. Allocate the angle in proportion to the time
-- of each leg. The two bounds then add to g(s + t)².
theorem timeSupportTriangle {g X Y Z A B C s t : ℝ}
    (gravity : 0 < g) (positive : 0 < s) (other : 0 < t)
    (first : s = brachistochroneDistance g X A) (second : t = brachistochroneDistance g Y B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (across : C ≤ A + B) (direct : Z ≤ X + Y) (left : X ≤ Y + Z) (right : Y ≤ X + Z) :
    brachistochroneDistance g Z C ≤ s + t := by
  have square : g * brachistochroneDistance g Z C ^ 2 ≤ g * (s + t) ^ 2 := by
    apply timeFromSupports gravity hz hc
    intro θ inside
    have angle := inside.1
    let α := θ * s / (s + t)
    let β := θ * t / (s + t)
    have firstAngle : 0 < α := by unfold α; positivity
    have secondAngle : 0 < β := by unfold β; positivity
    have total : α + β = θ := by unfold α β; field_simp
    have vertical := heightSupportTriangle firstAngle secondAngle total inside.2 direct left right
    have split : C + Z * phaseCotangent θ ≤
        (A + X * phaseCotangent α) + (B + Y * phaseCotangent β) := by linarith
    have bound (u w : ℝ) (leg : 0 < u)
        (support : 2 * (θ * u / (s + t)) * w ≤ g * u ^ 2) :
        2 * θ * w ≤ g * u * (s + t) := by
      apply (mul_le_mul_iff_left₀ (show 0 < u / (s + t) by positivity)).mp
      calc
        _ = 2 * (θ * u / (s + t)) * w := by ring
        _ ≤ g * u ^ 2 := support
        _ = _ := by field_simp
    have one := brachistochroneSupport gravity hx ha
      (show α ∈ Ioo 0 π from ⟨firstAngle, by linarith [inside.2]⟩)
    have two := brachistochroneSupport gravity hy hb
      (show β ∈ Ioo 0 π from ⟨secondAngle, by linarith [inside.2]⟩)
    rw [← first] at one
    rw [← second] at two
    refine le_trans (mul_le_mul_of_nonneg_left split (by positivity : 0 ≤ 2 * θ)) ?_
    rw [mul_add]
    exact (add_le_add (bound s _ positive one) (bound t _ other two)).trans_eq (by ring)
  have bound := (mul_le_mul_iff_right₀ gravity).mp square
  by_contra! larger
  nlinarith [sq_nonneg (brachistochroneDistance g Z C - (s + t))]

end
end Zorich.MathematicalAnalysis2.Chapter10
