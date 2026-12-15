import Zorich.MathematicalAnalysis1.Chapter06.Bonnet
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral

-- 380:52-53 correction ReversePositiveMean | Normalize each summand separately, then use concavity with weights proportional to the two quasi-norms.
theorem exercise_6_2_4_c_reverse_corrected {a b p : ℝ} {f g : ℝ → ℝ}
    (h : Proper f a b) (k : Proper g a b) (l : 0 < p) (r : p < 1)
    (sign : ∀ t ∈ Icc a b, |f t+g t| = |f t|+|g t|) :
    powerMean f p a b + powerMean g p a b ≤ powerMean (f+g) p a b := by
  let W (u : ℝ → ℝ) (t : ℝ) := |u t|^p
  let N (u : ℝ → ℝ) := ∫ t in a..b, W u t
  have I (u) (hu : Proper u a b) : IntervalIntegrable (W u) volume a b :=
    (bridge (exercise_6_2_4_a hu l.le)).1
  have Z (u) : 0 ≤ N u := integral_nonneg h.1.le fun t _ => rpow_nonneg (abs_nonneg _) _
  have E (u) : powerMean u p a b ^ p = N u := by
    change (N u ^ (1/p)) ^ p = _
    rw [one_div,rpow_inv_rpow (Z u) l.ne']
  let A := powerMean f p a b
  let B := powerMean g p a b
  have a₀ : 0 ≤ A := rpow_nonneg (Z f) _
  have b₀ : 0 ≤ B := rpow_nonneg (Z g) _
  have i := I (f+g) (proposition_6_1_4_a h k)
  change A+B ≤ (N (f+g))^(1/p)
  rw [one_div,le_rpow_inv_iff_of_pos (add_nonneg a₀ b₀) (Z _) l]
  rcases a₀.eq_or_lt with z|a₁
  · rw [← z,zero_add,show B^p = N g from E g]
    apply integral_mono_on h.1.le (I g k) i
    intro t ht
    simp only [W,Pi.add_apply,sign t ht]
    exact rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) l.le
  rcases b₀.eq_or_lt with z|b₁
  · rw [← z,add_zero,show A^p = N f from E f]
    apply integral_mono_on h.1.le (I f h) i
    intro t ht
    simp only [W,Pi.add_apply,sign t ht]
    exact rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) l.le
  have s := add_pos a₁ b₁
  let u := A/(A+B)
  let v := B/(A+B)
  have sum : u+v = 1 := by unfold u v; rw [← add_div,div_self s.ne']
  have cmp := integral_mono_on h.1.le
    (((I f h).const_mul (u/A^p)).add ((I g k).const_mul (v/B^p)))
    (i.const_mul ((A+B)^p)⁻¹) (by
      intro t ht
      have H := (concaveOn_rpow l.le r.le).2
        (show |f t|/A ∈ Ici (0:ℝ) from div_nonneg (abs_nonneg _) a₁.le)
        (show |g t|/B ∈ Ici (0:ℝ) from div_nonneg (abs_nonneg _) b₁.le)
        (show 0 ≤ u from div_nonneg a₁.le s.le) (show 0 ≤ v from div_nonneg b₁.le s.le) sum
      have eq : u*(|f t|/A)+v*(|g t|/B) = (|f t|+|g t|)/(A+B) := by
        unfold u v; field_simp <;> ring
      simp only [smul_eq_mul,eq,Real.div_rpow (abs_nonneg _) a₁.le,
        Real.div_rpow (abs_nonneg _) b₁.le,Real.div_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) s.le] at H
      simpa only [W,Pi.add_apply,sign t ht,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H)
  rw [integral_add ((I f h).const_mul _) ((I g k).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
  change u/A^p*N f + v/B^p*N g ≤ ((A+B)^p)⁻¹*N (f+g) at cmp
  rw [← E f,← E g,div_mul_cancel₀ u (rpow_pos_of_pos a₁ p).ne',
    div_mul_cancel₀ v (rpow_pos_of_pos b₁ p).ne',sum,inv_mul_eq_div] at cmp
  exact (one_le_div (rpow_pos_of_pos s p)).mp cmp
abbrev ReversePositiveMean := @exercise_6_2_4_c_reverse_corrected
end
end Zorich.MathematicalAnalysis1.Chapter06
