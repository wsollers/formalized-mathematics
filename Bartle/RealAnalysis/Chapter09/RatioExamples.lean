import Bartle.RealAnalysis.Chapter09.IntegralTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real

-- 273:35-46 RaabePowerLimit
theorem example_9_2_10_a (p : ℝ) : Lim (raabe (pTerm p)) p ∧ (Absolute (pTerm p) ↔ 1 < p) := by
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨example_3_1_6_a,(eventually_ge_atTop 1).mono
      fun n hn => by simp [show (n:ℝ) ≠ 0 by positivity]⟩
  have g := ((hasDerivAt_rpow_const (p := -p) (.inl one_ne_zero)).tendsto_slope_zero.comp t).neg
  simp only [one_rpow,mul_one,neg_neg] at g
  constructor
  · apply g.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
    rw [raabe,pRatio _ _ hn]; simp [smul_eq_mul]; ring
  · exact absolute_iff.trans summable_one_div_nat_rpow

def rationalTerm (n : ℕ) : ℝ := n/((n:ℝ)^2+1)
-- 273:51-62 RationalRaabeBoundary
theorem example_9_2_10_b : Lim (ratio rationalTerm) 1 ∧ Lim (raabe rationalTerm) 1 ∧
    (∀ (n : ℕ), n ≥ 1 → ((n:ℝ)-1)/n ≤ ratio rationalTerm n) ∧ divergent rationalTerm := by
  have u : NZ rationalTerm := fun n hn => by unfold rationalTerm; positivity
  have e (n : ℕ) (hn : 1 ≤ n) : ratio rationalTerm n =
      ((n:ℝ)+1)*(n^2+1)/(n*((n+1)^2+1)) := by
    unfold ratio rationalTerm; push_cast; rw [abs_of_nonneg (by positivity)]; field_simp <;> ring
  have l (n : ℕ) (hn : 1 ≤ n) : ((n:ℝ)-1)/n ≤ ratio rationalTerm n := by
    rw [e n hn]; field_simp; nlinarith
  have t := example_3_1_6_a
  have d := ((t.const_add 1).pow 2).add (t.pow 2)
  have a := ((t.const_add 1).mul ((t.pow 2).const_add 1)).div d (by norm_num)
  have b := (((t.pow 2).const_sub 1).add t).div d (by norm_num)
  norm_num at a b
  refine ⟨a.congr' ?_,b.congr' ?_,l,fun h => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [e n hn]; simp only [Pi.div_apply]; field_simp <;> ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [raabe,e n hn]; simp only [Pi.div_apply]; field_simp <;> ring
  · refine theorem_9_2_8_b u (le_refl 1) ?_ ((p266_l03
      (fun n _ => by unfold rationalTerm; positivity)).mpr h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    convert l n hn using 1; field_simp

def logSquare (n : ℕ) := if n ≤ 1 then (1:ℝ) else 1/((n:ℝ)*log n^2)
-- 273:32-33 RaabeEqualityCases
theorem p273_l32 : Absolute logSquare ∧ Lim (raabe logSquare) 1 ∧
    divergent (pTerm 1) ∧ Lim (raabe (pTerm 1)) 1 := by
  have p (n : ℕ) : 0 ≤ logSquare n := by unfold logSquare; split <;> positivity
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨(p266_l03 (fun n _ => p n)).mpr ?_,?_,by rw [show pTerm 1 = (fun n : ℕ => 1/(n:ℝ)) by funext n; simp [pTerm]]; exact example_3_7_6_b.2,
    (example_9_2_10_a 1).1⟩
  · apply (exercise_3_7_2 _).mpr (exercise_3_7_15_a (c := 2) (by norm_num))
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [logSquare,hn.not_ge]
  · have b := (example_9_2_10_a 1).1
    have q := b.add (t.inv_tendsto_atTop.const_mul 2)
    rw [mul_zero,add_zero] at q
    have g : ∀ᶠ n in atTop, raabe (pTerm 1) n ≤ raabe logSquare n ∧
        raabe logSquare n ≤ raabe (pTerm 1) n + 2*(log n)⁻¹ := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have en : (1:ℝ) < n := by exact_mod_cast hn
      have a := log_pos en
      have d := log_lt_log (by linarith : (0:ℝ) < n) (by linarith : (n:ℝ) < n+1)
      have l := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
      rw [log_div (by positivity) (by positivity)] at l
      have z : (n:ℝ)*(log (n+1)-log n) ≤ 1 := by field_simp at l; linarith
      have w : (n:ℝ)*(log (n+1)^2-log n^2) ≤ 2*log (n+1) := by
        nlinarith [mul_le_mul_of_nonneg_right z (show 0 ≤ log (n+1)+log n by linarith)]
      have v : (n:ℝ)*log n*(log (n+1)^2-log n^2) ≤ 2*log (n+1)^2 := by
        nlinarith [mul_le_mul_of_nonneg_right w a.le]
      unfold raabe ratio logSquare pTerm
      simp only [if_neg hn.not_ge,if_neg (show ¬ n+1 ≤ 1 by omega),Nat.cast_add,Nat.cast_one,rpow_one]
      have : 0 < log (n+1) := by linarith
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      try dsimp only [Function.comp_apply,Pi.inv_apply]
      constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n),mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le d.le 2) (Nat.cast_nonneg n)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b q (g.mono fun _ => And.left)
      (g.mono fun _ => And.right)

abbrev RaabePowerLimit := @example_9_2_10_a
abbrev RationalRaabeBoundary := @example_9_2_10_b
abbrev RaabeEqualityCases := @p273_l32

end
end Bartle.RealAnalysis.Chapter09
