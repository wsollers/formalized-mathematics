import Tao.Analysis2.Chapter04.ShiftedCoefficients
import Tao.Analysis2.Chapter04.TaylorCoefficients
import Tao.Analysis1.Chapter08.DoubleSums

/-! Exercise 4.2.8(d), PDF 85–86. The coefficient bounds use the
comparison series of Exercise 4.2.7 at the distance between centers. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {a b r s ε R C : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem exercise_4_2_8_d (h : Expansion E f a r c) (hs : centered b s ⊆ centered a r)
    (hε : 0 < ε) (he : ε < s) :
    ∃ C > 0, ∀ m, |shiftedCoefficients c a b m| ≤ C * (s-ε)⁻¹^m := by
  have hd := (exercise_4_2_8_a (hε.trans he) hs).1
  rw [abs_sub_comm] at hd
  have her : ε < r := by linarith [abs_nonneg (b-a)]
  obtain ⟨C,hC,hb⟩ := exercise_4_2_8_b h hε her
  have h₁ := sub_pos.mpr her
  have h₂ := sub_pos.mpr he
  refine ⟨C*(r-ε)/(s-ε),by positivity,fun m => ?_⟩
  apply le_trans (translatedSeriesComparison (show |b-a| < r-ε by linarith) hb m).2
  calc
    _ ≤ C * ((r-ε) / (s-ε)^(m+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h₁.le (by positivity)
        (pow_le_pow_left₀ h₂.le (by linarith) _)) hC.le
    _ = _ := by rw [pow_succ,inv_pow]; field_simp

abbrev TranslatedCoefficientBound := @exercise_4_2_8_d

end

end Tao.Analysis2.Chapter04
