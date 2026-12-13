import Abbott.UnderstandingAnalysis.Chapter05.Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

open Real
variable {a b x : ℝ}
noncomputable def weierstrass (a b x : ℝ) := ∑' n : ℕ, a^n*cos (b^n*x)
theorem cosineBound (ha : 0 < a) (b x : ℝ) (n : ℕ) :
    ‖a^n*cos (b^n*x)‖ ≤ a^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ha _)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem theorem_P174L027 (ha : 0 < a) (hu : a < 1) (b : ℝ) : Continuous (weierstrass a b) :=
  continuous_tsum (f := fun n x => a^n*cos (b^n*x))
    (fun _ => continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
    (summable_geometric_of_lt_one ha.le hu) (fun n x => cosineBound ha b x n)
abbrev ContinuousCosineSeries := @theorem_P174L027

-- Center the frequency index at n and use a second difference of step b⁻ⁿ.
noncomputable def amplitude (a b : ℝ) (k : ℤ) := a^k*(2-2*cos (b^k))
noncomputable def modes (a b x : ℝ) (n : ℕ) (t : ℝ) (k : ℤ) :=
  if -(n:ℤ) ≤ k then amplitude a b k*cos (b^k*(b^n*x+t)) else 0

theorem amplitudePos (ha : 0 < a) (b : ℝ) (k : ℤ) : 0 ≤ amplitude a b k :=
  mul_nonneg (by positivity) (by linarith [cos_le_one (b^k)])
theorem modeBound (ha : 0 < a) (b x : ℝ) (n : ℕ) (t : ℝ) (k : ℤ) :
    |modes a b x n t k| ≤ amplitude a b k := by
  unfold modes; split
  · rw [abs_mul,abs_of_nonneg (amplitudePos ha b k)]
    exact mul_le_of_le_one_right (amplitudePos ha b k) (abs_cos_le_one _)
  rw [abs_zero]; exact amplitudePos ha b k
theorem amplitudeSum (ha : 0 < a) (hu : a < 1) (hb : 1 < b) (hab : 1 ≤ a*b) :
    Summable (amplitude a b) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine ((summable_geometric_of_lt_one ha.le hu).mul_left 4).of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (amplitudePos ha _ _),amplitude,zpow_natCast,zpow_natCast,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (b^n)]) (by positivity)
  have hb' : 0 < b := by linarith
  have h : 1 < a*b^2 := by nlinarith [mul_le_mul_of_nonneg_right hab hb'.le]
  refine (summable_geometric_of_lt_one (by positivity : 0 ≤ (a*b^2)⁻¹)
    (inv_lt_one_of_one_lt₀ h)).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (amplitudePos ha _ _),amplitude]
  have u (r : ℝ) : 2-2*cos r ≤ r^2 := by
    have e := cos_two_mul_eq_one_sub (r/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
    nlinarith [show sin (r/2)^2 ≤ (r/2)^2 from sin_sq_le_sq]
  refine (mul_le_mul_of_nonneg_left (u _) (by positivity : 0 ≤ a^(-(n:ℤ)))).trans_eq ?_
  rw [inv_pow,mul_pow,pow_right_comm b,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,mul_inv]

theorem modeIdentity (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (x : ℝ) (n : ℕ) (t : ℝ) :
    (∑' k, modes a b x n t k) =
    (2*weierstrass a b (x+t/b^n)-weierstrass a b (x+(t+1)/b^n)-
      weierstrass a b (x+(t-1)/b^n))/a^n := by
  let j := fun m : ℕ => (m:ℤ)-n
  have ij : Function.Injective j := by intro m l e; unfold j at e; omega
  have s : Function.support (modes a b x n t) ⊆ range j := by
    intro k hk
    have h : -(n:ℤ) ≤ k := by
      by_contra e; exact hk (if_neg e)
    exact ⟨(k+n).toNat,by unfold j; omega⟩
  have u (y : ℝ) : Summable (fun i : ℕ => a^i*cos (b^i*y)) :=
    (summable_geometric_of_lt_one ha.le hu).of_norm_bounded (cosineBound ha b y)
  unfold weierstrass
  rw [← ij.tsum_eq s,← tsum_mul_left,← ((u _).mul_left 2).tsum_sub (u _),
    ← (((u _).mul_left 2).sub (u _)).tsum_sub (u _),← tsum_div_const]
  apply tsum_congr
  intro m
  unfold modes j amplitude
  rw [if_pos (by omega),zpow_sub₀ ha.ne',zpow_sub₀ hb.ne',zpow_natCast,zpow_natCast,
    zpow_natCast,zpow_natCast]
  have e (r : ℝ) : b^m*(x+r/b^n) = b^m/b^n*(b^n*x+r) := by field_simp
  rw [e,e,e,← add_assoc,← add_sub_assoc,
    mul_add _ (b^n*x+t),mul_sub _ (b^n*x+t),mul_one,
    cos_add,cos_sub]
  ring

end Abbott.UnderstandingAnalysis.Chapter05
